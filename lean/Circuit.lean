import Std

namespace Carry

/- A signal denotes a Boolean function on all assignments. Only inputs
with index below n are available as wires. The two bits are independent. -/
abbrev Assignment := Nat → Bool × Bool
abbrev Signal := Assignment → Bool
def K (b : Bool) : Signal := fun _ => b
def propBit (i : Nat) : Signal := fun x => (x i).1
def genBit (i : Nat) : Signal := fun x => (x i).2

/- Choose an operation by its identity. False selects OR, true selects AND. -/
def op (b : Bool) (x y : Signal) : Signal := fun a =>
  if b then x a && y a else x a || y a

theorem leftId (b : Bool) (x : Signal) : op b (K b) x = x := by
  funext a; cases b <;> simp [op,K]
theorem rightId (b : Bool) (x : Signal) : op b x (K b) = x := by
  funext a; cases b <;> simp [op,K]
theorem assoc (b : Bool) (x y z : Signal) : op b (op b x y) z = op b x (op b y z) := by
  funext a; cases b <;> simp [op,Bool.and_assoc,Bool.or_assoc]
theorem comm (b : Bool) (x y : Signal) : op b x y = op b y x := by
  funext a; cases b <;> simp [op,Bool.and_comm,Bool.or_comm]
theorem distribute (b : Bool) (x y z : Signal) :
    op (!b) x (op b y z) = op b (op (!b) x y) (op (!b) x z) := by
  funext a; unfold op; cases b <;> cases x a <;> simp

/- Gate records contain the two input functions and a positive output
deadline (one above the input deadline). Validity demands actual earlier
sources with those functions. Equal functions can share a source. -/
structure Gate where
  kind : Bool
  left : Signal
  right : Signal
  level : Nat

def Source (n : Nat) (g : List Gate) (w : Signal) (d : Nat) : Prop :=
  (∃ i, i < n ∧ (w = propBit i ∨ w = genBit i)) ∨
  ∃ a ∈ g, w = op a.kind a.left a.right ∧ a.level+1 ≤ d

inductive Legal (n : Nat) : List Gate → Prop
  | nil : Legal n []
  | cons {g a} : Legal n g → Source n g a.left a.level → Source n g a.right a.level →
      Legal n (a::g)

structure Net (n : Nat) where
  gates : List Gate
  legal : Legal n gates

variable {n : Nat} {G H J : Net n} {x y : Signal} {d e k l : Nat}

/- Constants are placeholders for folding. They cannot occur as gate
inputs unless an actual source computes them. -/
def Ready (G : Net n) (x : Signal) (d : Nat) :=
  (∃ b, x = K b) ∨ Source n G.gates x d

structure Grow (G H : Net n) (k : Nat) : Prop where
  sub : G.gates ⊆ H.gates
  cost : H.gates.length ≤ G.gates.length + k

theorem Grow.id (G : Net n) : Grow G G 0 := ⟨fun _ h => h,Nat.le_refl _⟩

theorem Grow.thenDo (a : Grow G H k) (b : Grow H J l) : Grow G J (k+l) := by
  exact ⟨List.Subset.trans a.sub b.sub, by have := a.cost; have bc := b.cost; omega⟩

theorem Grow.allow (a : Grow G H k) (h : k ≤ l) : Grow G H l :=
  ⟨a.sub, by have := a.cost; omega⟩

theorem Grow.keep (a : Grow G H k) (r : Ready G x d) : Ready H x d := by
  rcases r with c|i|⟨t,ht,h⟩
  · exact .inl c
  · exact .inr (.inl i)
  · exact .inr (.inr ⟨t,a.sub ht,h⟩)

theorem Ready.delay (r : Ready G x d) (h : d ≤ e) : Ready G x e := by
  rcases r with c|i|⟨t,ht,eq,le⟩
  · exact .inl c
  · exact .inr (.inl i)
  · exact .inr (.inr ⟨t,ht,eq,by omega⟩)

theorem constant (G : Net n) (b : Bool) (d : Nat) : Ready G (K b) d := .inl ⟨b,rfl⟩

theorem simplifyConstant (b c : Bool) (r : Ready G y d) : Ready G (op b (K c) y) d := by
  by_cases same : c = b
  · rw [same,leftId]; exact r
  · left
    refine ⟨c,?_⟩
    funext a
    cases b <;> cases c <;> simp_all [op,K]

theorem emit (b : Bool) (rx : Ready G x d) (ry : Ready G y d) :
    ∃ H, Grow G H 1 ∧ Ready H (op b x y) (d+1) := by
  rcases rx with ⟨c,rfl⟩|sx
  · exact ⟨G,(Grow.id G).allow (by decide),(simplifyConstant b c ry).delay (by omega)⟩
  rcases ry with ⟨c,rfl⟩|sy
  · rw [comm]
    exact ⟨G,(Grow.id G).allow (by decide),(simplifyConstant b c (.inr sx)).delay (by omega)⟩
  let a : Gate := ⟨b,x,y,d⟩
  let H : Net n := ⟨a::G.gates,.cons G.legal sx sy⟩
  exact ⟨H,⟨List.subset_cons_of_subset _ (fun _ h => h),Nat.le_refl _⟩,
    .inr (.inr ⟨a,by simp [H],rfl,Nat.le_refl _⟩)⟩

/- Build a range of outputs in a common circuit, retaining earlier work.
The postcondition must be preserved when more gates are added. -/
theorem batch (G : Net n) (P : Nat → Net n → Prop) (m k : Nat)
    (mono : ∀ {i A B c}, Grow A B c → P i A → P i B)
    (each : ∀ i, i < m → ∀ H c, Grow G H c → ∃ J, Grow H J k ∧ P i J) :
    ∃ H, Grow G H (m*k) ∧ ∀ i, i < m → P i H := by
  induction m with
  | zero => exact ⟨G,by simpa using Grow.id G,by simp⟩
  | succ m ih =>
    obtain ⟨H,hg,prev⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨J,hj,next⟩ := each m (by omega) H _ hg
    refine ⟨J,by rw [Nat.succ_mul]; exact hg.thenDo hj,?_⟩
    intro i hi
    by_cases e : i = m
    · exact e.symm ▸ next
    · exact mono hj (prev i (by omega))

/- A single-output tree above a shared set of signals. The depth d is
relative to D. A later leaf can only occur at a sufficiently late time. -/
inductive Tree (G : Net n) (D : Nat) : Signal → Nat → Prop
  | leaf {w d} : Ready G w (D+d) → Tree G D w d
  | node {x y d} (b : Bool) : Tree G D x d → Tree G D y d → Tree G D (op b x y) (d+1)

variable {D : Nat}

theorem Tree.realize (t : Tree G D x d) :
    ∃ H, Grow G H (2^d - 1) ∧ Ready H x (D+d) := by
  suffices aux : ∀ A c, Grow G A c → ∃ H, Grow A H (2^d-1) ∧ Ready H x (D+d) from
    aux G 0 (Grow.id G)
  induction t with
  | leaf r =>
    intro A c g
    exact ⟨A,(Grow.id A).allow (Nat.zero_le _),g.keep r⟩
  | @node x y d b _ _ ix iy =>
    intro A c g
    obtain ⟨B,u,hx⟩ := ix A c g
    obtain ⟨C,v,hy⟩ := iy B _ (g.thenDo u)
    obtain ⟨E,w,out⟩ := emit b (v.keep hx) hy
    have := Nat.two_pow_pos d
    exact ⟨E,((u.thenDo v).thenDo w).allow (by rw [Nat.pow_succ]; omega),out⟩

/- A block has a transfer function and one factor per orientation.
The law gives the value at an arbitrary incoming carry. -/
structure Block where
  run : Signal → Signal
  factor : Bool → Signal
  law : ∀ b z, run z = op b (run (K b)) (op (!b) (factor b) z)

def idle : Block where
  run z := z
  factor b := K (!b)
  law b z := by simp [leftId]

/- Join a lower interval u and a higher interval v. -/
def join (u v : Block) : Block where
  run z := v.run (u.run z)
  factor b := op (!b) (v.factor b) (u.factor b)
  law b z := by
    rw [v.law b (u.run z), u.law b z, distribute, ← assoc,
      ← v.law b (u.run (K b)), assoc (!b)]

theorem joinIdle (u : Block) : join u idle = u := by
  cases u
  simp [join,idle,leftId]

theorem idleJoin (u : Block) : join idle u = u := by
  cases u
  simp [join,idle,rightId]

theorem joinAssoc (u v w : Block) : join (join u v) w = join u (join v w) := by
  simp [join,assoc]

def segment (f : Nat → Block) (i : Nat) : Nat → Block
  | 0 => idle
  | m+1 => join (segment f i m) (f (i+m))

theorem splitSegment (f : Nat → Block) (i m l : Nat) :
    segment f i (m+l) = join (segment f i m) (segment f (i+m) l) := by
  induction l with
  | zero => simp [segment,joinIdle]
  | succ l ih => rw [Nat.add_succ,segment,segment,ih,joinAssoc,Nat.add_assoc]

theorem singleton (f : Nat → Block) (i : Nat) : segment f i 1 = f i := by
  simp [segment,idleJoin]

end Carry
