import Prefixes

namespace Carry

def bit (p g : Signal) : Block where
  run z := op false g (op true p z)
  factor b := if b then g else p
  law b z := by
    funext a
    unfold op K
    cases b <;> cases hg : g a <;> cases hp : p a <;> simp [hg,hp]

def raw (n i : Nat) : Block :=
  if i < n then bit (propBit i) (genBit i) else bit (K false) (K false)

def carry : Nat → Signal
  | 0 => K false
  | i+1 => op false (genBit i) (op true (propBit i) (carry i))

variable {n : Nat} {G H : Net n} {D r i t c : Nat} {u : Block}

theorem rawCarry (h : i ≤ n) : (segment (raw n) 0 i).run (K false) = carry i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [segment,Nat.zero_add,carry]
    change (raw n i).run ((segment (raw n) 0 i).run (K false)) = _
    rw [ih (by omega),raw,if_pos (by omega)]
    rfl

theorem bitInfo (G : Net n) (i : Nat) : Info G 0 0 (raw n i) := by
  have aux (p g : Signal) (hp : Ready G p 0) (hg : Ready G g 0) : Info G 0 0 (bit p g) := by
    refine ⟨hp,?_⟩
    have e : (bit p g).run (K false) = g := by funext a; simp [bit,K,op]
    rw [e]; exact hg
  unfold raw
  split
  · rename_i h
    exact aux _ _ (.inr (.inl ⟨i,h,.inl rfl⟩)) (.inr (.inl ⟨i,h,.inr rfl⟩))
  · exact aux _ _ (constant _ _ _) (constant _ _ _)

theorem bitSummary (G : Net n) (i : Nat) :
    ∃ H, Grow G H 1 ∧ Summary H 0 2 (raw n i) := by
  have aux (p g : Signal) (hp : Ready G p 0) (hg : Ready G g 0) :
      ∃ H, Grow G H 1 ∧ Summary H 0 2 (bit p g) := by
    obtain ⟨H,a,v⟩ := emit false hg hp
    refine ⟨H,a,?_,?_⟩
    · intro b; cases b
      · exact a.keep hp
      · exact a.keep hg
    · intro b
      cases b
      · have e : (bit p g).run (K false) = g := by funext x; simp [bit,K,op]
        rw [e]; exact (a.keep hg).delay (by decide)
      · have e : (bit p g).run (K true) = op false g p := by funext x; simp [bit,K,op]
        rw [e]; exact v.delay (by decide)
  unfold raw
  split
  · rename_i h
    exact aux _ _ (.inr (.inl ⟨i,h,.inl rfl⟩)) (.inr (.inl ⟨i,h,.inr rfl⟩))
  · exact aux _ _ (constant _ _ _) (constant _ _ _)

theorem Summary.keep (x : Summary G D r u) (g : Grow G H c) : Summary H D r u :=
  ⟨fun b => g.keep (x.1 b),fun z => g.keep (x.2 z)⟩

variable {f : Nat → Block}

theorem fourFactor (p : Prepared G D r f i 4) (b : Bool) :
    ∃ H, Grow G H 3 ∧ Ready H ((segment f i 4).factor b) (D+2) := by
  obtain ⟨ps,len,fast,eq⟩ := factors p b
  have t := balanced (d := 2) (!b) fast (by rw [len]; decide)
  rw [eq] at t
  exact t.realize

theorem fourValue (p : Prepared G D r f i 4) (big : 4 ≤ 2^r) (z : Bool) :
    ∃ H, Grow G H (2^(r+3)-1) ∧ Ready H ((segment f i 4).run (K z)) (D+(r+3)) := by
  obtain ⟨ys,len,fast,eq⟩ := expand p (by decide) false z (ps := []) (by simp [AtTime]) big
  rw [fold,leftId] at eq
  have t := balanced (d := 2) false fast (by rw [len]; decide)
  rw [eq] at t
  exact t.realize

def width (t : Nat) := 2^(2*t)
theorem width_step (t : Nat) : width (t+1) = 4*width t := by
  unfold width
  rw [show 2*(t+1) = 2+2*t by omega,Nat.pow_add]

/- Four children. The tree bound for the two values grows like 2^t at
each node. Summing over the four-way tree is still linear in its leaves. -/
theorem summarize (G : Net n) (i t : Nat) :
    ∃ H, Grow G H (128*width t - 64*2^t) ∧
      Summary H (2*t) (t+2) (segment (raw n) i (width t)) := by
  induction t generalizing G i with
  | zero =>
    obtain ⟨H,a,x⟩ := bitSummary G i
    rw [show width 0 = 1 from rfl,singleton]
    exact ⟨H,a.allow (by decide),x⟩
  | succ t ih =>
    let f := blocks (raw n) i (width t)
    let P := fun j (A : Net n) => Summary A (2*t) (t+2) (f j)
    obtain ⟨A,a,ha⟩ := batch G P 4 (128*width t - 64*2^t)
      (fun g x => Summary.keep x g) (fun j _ E _ _ => ih E (i+j*width t))
    have p : Prepared A (2*t) (t+2) f 0 4 := fun j hj => by rw [Nat.zero_add]; exact ha j hj
    have big : 4 ≤ 2^(t+2) :=
      Nat.pow_le_pow_right (by decide : 2 > 0) (show 2 ≤ t+2 by omega)
    obtain ⟨B,b,f0⟩ := fourFactor p false
    obtain ⟨C,c,f1⟩ := fourFactor (p.keep b) true
    obtain ⟨E,e,v0⟩ := fourValue (p.keep (b.thenDo c)) big false
    obtain ⟨F,g,v1⟩ := fourValue (p.keep ((b.thenDo c).thenDo e)) big true
    rw [width_step,← flatten]
    refine ⟨F,((((a.thenDo b).thenDo c).thenDo e).thenDo g).allow ?_,?_,?_⟩
    · have lo : 2^t ≤ width t := Nat.pow_le_pow_right (by decide) (by omega)
      have pos := Nat.two_pow_pos t
      rw [show 2^(t+2+3) = 2^t*32 by rw [show t+2+3=t+5 by omega,Nat.pow_add],Nat.pow_succ 2 t]
      omega
    · intro z
      cases z
      · exact ((c.thenDo (e.thenDo g)).keep f0).delay (by omega)
      · exact ((e.thenDo g).keep f1).delay (by omega)
    · intro z
      cases z
      · exact (g.keep v0).delay (by omega)
      · exact v1.delay (by omega)

theorem prepare (G : Net n) (m t : Nat) :
    ∃ H, Grow G H (m*(128*width t)) ∧
      Prepared H (2*t) (t+6) (blocks (raw n) 0 (width t)) 0 m := by
  let f := blocks (raw n) 0 (width t)
  let P := fun j (A : Net n) => Summary A (2*t) (t+2) (f j)
  obtain ⟨A,a,ha⟩ := batch G P m (128*width t)
    (fun g x => Summary.keep x g) (fun j _ E _ _ => by
      obtain ⟨F,g,y⟩ := summarize E (0+j*width t) t
      exact ⟨F,g.allow (by omega),y⟩)
  refine ⟨A,a,?_⟩
  intro j hj
  rw [Nat.zero_add]
  exact ⟨(ha j hj).1,fun z => ((ha j hj).2 z).delay (by omega)⟩

#print axioms summarize
#print axioms prepare
end Carry
