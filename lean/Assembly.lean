import Summaries

namespace Carry

variable {n : Nat} {G : Net n} {u : Block} {i h t j : Nat} {x : Signal}

/- Two gates connect a local prefix to a boundary carry. -/
theorem applyPrefix (localPair : Info G h h u) (inc : Ready G x h) :
    ∃ H, Grow G H 2 ∧ Ready H (u.run x) (h+2) := by
  obtain ⟨A,a,p⟩ := emit true localPair.1 inc
  obtain ⟨B,b,q⟩ := emit false ((a.keep localPair.2).delay (Nat.le_succ _)) p
  rw [u.law false x]
  exact ⟨B,a.thenDo b,q⟩

def Done (G : Net n) (i w d : Nat) :=
  ∀ l, l ≤ w → Ready G ((segment (raw n) 0 (i+l)).run (K false)) d

theorem finishBlock (inc : Ready G ((segment (raw n) 0 i).run (K false)) h)
    (slow : 8*t ≤ h) :
    ∃ H, Grow G H (8*width t) ∧ Done H i (width t) (h+2) := by
  obtain ⟨A,a,pa⟩ := localPrefixes (k := 2*t) (d := 0) (G := G) (f := raw n) (i := i)
    (fun j _ => bitInfo G (i+j))
  let P := fun j (E : Net n) =>
    Ready E ((segment (raw n) 0 (i+(j+1))).run (K false)) (h+2)
  have step : ∀ j, j < width t → ∀ E c, Grow A E c → ∃ F, Grow E F 2 ∧ P j F := by
    intro j hj E c g
    have pair := (pa (j+1) hj).keep g
    unfold P
    rw [splitSegment,Nat.zero_add]
    exact applyPrefix (h := h) (x := (segment (raw n) 0 i).run (K false))
      (u := segment (raw n) i (j+1)) (pair.delay (by omega) (by omega)) ((a.thenDo g).keep inc)
  obtain ⟨B,b,all⟩ := batch A P (width t) 2 (fun g r => g.keep r) step
  refine ⟨B,(a.thenDo b).allow (by unfold width; omega),?_⟩
  intro l hl
  cases l with
  | zero => exact ((a.thenDo b).keep inc).delay (by omega)
  | succ l => exact all l hl

def deadline (t j : Nat) := max (8*t) (2*t+(t+6+1+1+j)+1)

def charge (t j : Nat) := 2^j * (128*width t) +
  2^j*((j+1)*(2*2^(t+6+1)+3)) + 2^j * (8*width t)

def empty (n : Nat) : Net n := ⟨[],.nil⟩

theorem assemble (room : n ≤ 2^j*width t) (rate : 8*(t+6+1+1+j) ≤ 2^(t+6+1)) :
    ∃ H : Net n, H.gates.length ≤ charge t j ∧
      ∀ i, i ≤ n → Ready H (carry i) (deadline t j+2) := by
  let w := width t
  let M := 2^j
  let d := deadline t j
  obtain ⟨A,a,pa⟩ := prepare (empty n) M t
  obtain ⟨B,b,pb⟩ := boundaries (j := j) pa rate
  let P := fun k (E : Net n) => Done E (k*w) w (d+2)
  have each : ∀ k, k < M → ∀ E c, Grow B E c → ∃ F, Grow E F (8*w) ∧ P k F := by
    intro k hk E c g
    have inc := (pb k (Nat.le_of_lt hk)).2
    rw [flatten] at inc
    exact finishBlock ((g.keep inc).delay (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
  obtain ⟨C,c,pc⟩ := batch B P M (8*w) (fun g r l hl => g.keep (r l hl)) each
  refine ⟨C,by simpa [empty,charge,M,w] using ((a.thenDo b).thenDo c).cost,?_⟩
  intro i hi
  rw [← rawCarry hi]
  have wp : 0 < w := Nat.two_pow_pos _
  by_cases lt : i < M*w
  · have km : i/w < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
    have eq : i/w*w + i%w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have out := pc _ km _ (Nat.le_of_lt (Nat.mod_lt i wp))
    rw [eq] at out
    exact out
  · have endp : i = M*w := Nat.le_antisymm (Nat.le_trans hi room) (Nat.le_of_not_gt lt)
    have pos : 0 < M := Nat.two_pow_pos _
    have eq : (M-1)*w + w = i := by rw [← Nat.succ_mul,show (M-1).succ = M by omega,endp]
    have out := pc (M-1) (by omega) w (Nat.le_refl _)
    rw [eq] at out
    exact out

/- Drop even unused gates beyond the output deadline. -/
def before (d : Nat) (g : List Gate) := g.filter fun a => decide (a.level < d)

theorem Source.trim {g : List Gate} {d : Nat} (s : Source n g x h) (le : h ≤ d) :
    Source n (before d g) x h := by
  rcases s with input|⟨a,ha,e,l⟩
  · exact .inl input
  · exact .inr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true (by omega)⟩,e,l⟩

theorem Legal.trim {g : List Gate} (ok : Legal n g) (d : Nat) : Legal n (before d g) := by
  induction ok with
  | nil => exact .nil
  | @cons g a _ left right ih =>
    by_cases h : a.level < d
    · have eq : before d (a::g) = a::before d g := by simp [before,h]
      rw [eq]
      exact .cons ih (left.trim (by omega)) (right.trim (by omega))
    · simpa [before,h] using ih

theorem genuine {i : Nat} (v : Ready G (carry (i+1)) h) :
    Source n G.gates (carry (i+1)) h := by
  rcases v with ⟨b,hb⟩|s
  · have impossible := congrFun hb (fun _ => (false,!b))
    cases b <;> simp [carry,genBit,propBit,K,op] at impossible
  · exact s

/- A single legal list, bounded at every gate, with an actual source
for each output. Equality here is equality on the whole input space. -/
def AllCarries (n size depth : Nat) :=
  ∃ g : List Gate, Legal n g ∧ g.length ≤ size ∧
    (∀ a ∈ g, a.level + 1 ≤ depth) ∧
    ∀ i, i < n → Source n g (carry (i+1)) depth

theorem build {size depth : Nat} (room : n ≤ 2^j*width t)
    (rate : 8*(t+6+1+1+j) ≤ 2^(t+6+1)) (small : charge t j ≤ size)
    (fast : deadline t j+2 ≤ depth) : AllCarries n size depth := by
  obtain ⟨H,cost,out⟩ := assemble room rate
  refine ⟨before depth H.gates,H.legal.trim _,?_,?_,?_⟩
  · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans cost small)
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · intro i hi
    exact (genuine ((out (i+1) hi).delay fast)).trim (Nat.le_refl _)

#print axioms assemble
#print axioms build
end Carry
