import Path

namespace Carry

/- A carry with zero input by time h and its propagate by time d. -/
def Info {n : Nat} (G : Net n) (d h : Nat) (u : Block) :=
  Ready G (u.factor false) d ∧ Ready G (u.run (K false)) h

def Prefixes {n : Nat} (G : Net n) (d h : Nat) (f : Nat → Block) (i m : Nat) :=
  ∀ l, l ≤ m → Info G d h (segment f i l)

variable {n : Nat} {G H : Net n} {d h k i j m D r : Nat} {u v : Block} {f : Nat → Block}

theorem Info.keep (x : Info G d h u) (g : Grow G H k) : Info H d h u :=
  ⟨g.keep x.1,g.keep x.2⟩

theorem Info.delay {e l : Nat} (x : Info G d h u) (de : d ≤ e) (hl : h ≤ l) :
    Info G e l u := ⟨x.1.delay de,x.2.delay hl⟩

theorem Info.zero : Info G d h idle := ⟨constant _ _ _,constant _ _ _⟩

/- One gate on the high carry, two on the incoming low carry.
The prefix propagate can run independently. -/
theorem merge (lo : Info G d h u) (hi : Info G d (h+1) v) (le : d ≤ h) :
    ∃ H, Grow G H 3 ∧ Info H (d+1) (h+2) (join u v) := by
  obtain ⟨A,a,x⟩ := emit true (hi.1.delay le) lo.2
  obtain ⟨B,b,y⟩ := emit false (a.keep hi.2) x
  have g := a.thenDo b
  obtain ⟨C,c,z⟩ := emit true (g.keep hi.1) (g.keep lo.1)
  refine ⟨C,g.thenDo c,z,?_⟩
  change Ready C (v.run (u.run (K false))) _
  rw [v.law false (u.run (K false))]
  exact c.keep y

theorem boundaries (p : Prepared G D r f i (2^j)) (rate : 8*(r+1+1+j) ≤ 2^(r+1)) :
    ∃ H, Grow G H (2^j * ((j+1)*(2*2^(r+1)+3))) ∧
      Prefixes H (D+j) (D+(r+1+1+j)+1) f i (2^j) := by
  induction j generalizing G i with
  | zero =>
    refine ⟨G,(Grow.id G).allow (Nat.zero_le _),?_⟩
    intro l le
    have : l = 0 ∨ l = 1 := by rw [Nat.pow_zero] at le; omega
    rcases this with rfl|rfl
    · exact Info.zero
    · rw [singleton]
      have ready := p 0 (by decide)
      exact ⟨ready.1 false,(ready.2 false).delay (by omega)⟩
  | succ j ih =>
    let m := 2^j
    let h := D+(r+1+1+j)
    let T := 2*2^(r+1)
    have len : 2^(j+1) = m+m := by rw [Nat.pow_succ]; unfold m; omega
    have low := p.low (show 2^j ≤ 2^(j+1) by rw [len]; exact Nat.le_add_right _ _)
    have high := p.high (show m+2^j ≤ 2^(j+1) by rw [len]; exact Nat.le_refl _)
    have smaller : 8*(r+1+1+j) ≤ 2^(r+1) := by omega
    obtain ⟨A,a,pa⟩ := ih low smaller
    obtain ⟨B,b,pb⟩ := ih (high.keep a) smaller
    obtain ⟨C,c,top⟩ := oneOutput (low.keep (a.thenDo b)) smaller
    let P := fun k (N : Net n) => Info N (D+j+1) (h+2) (segment f i (m+(k+1)))
    have step : ∀ k, k < m → ∀ E t, Grow C E t → ∃ F, Grow E F 3 ∧ P k F := by
      intro k hk E t g
      unfold P
      rw [splitSegment]
      apply merge (h := h)
      · exact ⟨(b.thenDo (c.thenDo g)).keep (pa m (Nat.le_refl _)).1,g.keep top⟩
      · exact (pb (k+1) (by unfold m at hk; omega)).keep (c.thenDo g)
      · unfold h; omega
    obtain ⟨E,e,rest⟩ := batch C P m 3 (fun g v => Info.keep v g) step
    refine ⟨E,(((a.thenDo b).thenDo c).thenDo e).allow ?_,?_⟩
    · rw [len]
      change m*((j+1)*(T+3)) + m*((j+1)*(T+3)) + m*T + m*3 ≤ (m+m)*((j+1+1)*(T+3))
      rw [Nat.add_mul m m,Nat.succ_mul (j+1),Nat.mul_add m,Nat.mul_add m T]
      omega
    · intro l le
      rw [len] at le
      by_cases small : l ≤ m
      · exact ((pa l small).keep (b.thenDo (c.thenDo e))).delay (by omega) (by omega)
      · obtain ⟨k,hk,eq⟩ : ∃ k, k < m ∧ l = m+(k+1) := ⟨l-m-1,by omega,by omega⟩
        rw [eq]
        exact rest k hk

/- Pack fixed-width consecutive segments into a new sequence. -/
def blocks (f : Nat → Block) (i w j : Nat) := segment f (i+j*w) w

theorem flatten (f : Nat → Block) (i w j : Nat) :
    segment (blocks f i w) 0 j = segment f i (j*w) := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    rw [segment,Nat.succ_mul,splitSegment f i (j*w),ih,Nat.zero_add]
    rfl

/- Local prefix pairs. Recurse on adjacent pairs, then fill missing odd
prefixes. Geometric work and at most four more levels per doubling. -/
theorem localPrefixes (given : ∀ j, j < 2^k → Info G d d (f (i+j))) :
    ∃ H, Grow G H (6*(2^k-1)) ∧ Prefixes H (d+4*k) (d+4*k) f i (2^k) := by
  induction k generalizing G d f i with
  | zero =>
    refine ⟨G,(Grow.id G).allow (Nat.zero_le _),?_⟩
    intro l le
    have : l = 0 ∨ l = 1 := by rw [Nat.pow_zero] at le; omega
    rcases this with rfl|rfl
    · exact Info.zero
    · rw [singleton]
      exact given 0 (by decide)
  | succ k ih =>
    let m := 2^k
    let pairs := blocks f i 2
    have len : 2^(k+1) = m*2 := Nat.pow_succ _ _
    let P := fun j (N : Net n) => Info N (d+2) (d+2) (pairs j)
    have step : ∀ j, j < m → ∀ E t, Grow G E t → ∃ F, Grow E F 3 ∧ P j F := by
      intro j hj E t g
      have x := (given (j*2) (by rw [len]; omega)).keep g
      have y := (given (j*2+1) (by rw [len]; omega)).keep g
      rw [← Nat.add_assoc] at y
      obtain ⟨F,a,v⟩ := merge x (y.delay (Nat.le_refl _) (Nat.le_succ _)) (Nat.le_refl _)
      refine ⟨F,a,?_⟩
      unfold P pairs blocks
      rw [show 2 = 1+1 from rfl,splitSegment,singleton,singleton]
      exact v.delay (by omega) (by omega)
    obtain ⟨A,a,pa⟩ := batch G P m 3 (fun g v => Info.keep v g) step
    obtain ⟨B,b,pb⟩ := ih (i := 0) (f := pairs) (d := d+2) (G := A)
      (fun j hj => by rw [Nat.zero_add]; exact pa j hj)
    let h := d+2+4*k
    have even (j : Nat) (hj : j ≤ m) : Info B h h (segment f i (j*2)) := by
      rw [← flatten]
      exact pb j hj
    let Q := fun j (N : Net n) => Info N (h+2) (h+2) (segment f i (j*2+1))
    have fill : ∀ j, j < m → ∀ E t, Grow B E t → ∃ F, Grow E F 3 ∧ Q j F := by
      intro j hj E t g
      have x := (even j (by omega)).keep g
      have y := (given (j*2) (by rw [len]; omega)).keep ((a.thenDo b).thenDo g)
      obtain ⟨F,c,v⟩ := merge x (y.delay (by unfold h; omega) (by unfold h; omega)) (Nat.le_refl _)
      refine ⟨F,c,?_⟩
      unfold Q
      rw [segment]
      exact v.delay (by omega) (by omega)
    obtain ⟨C,c,pc⟩ := batch B Q m 3 (fun g v => Info.keep v g) fill
    refine ⟨C,((a.thenDo b).thenDo c).allow ?_,?_⟩
    · rw [len]; unfold m; have := Nat.two_pow_pos k; omega
    · intro l le
      rw [len] at le
      have time : d+4*(k+1) = h+2 := by unfold h; omega
      rw [time]
      by_cases e : l = l/2*2
      · rw [e]; exact ((even _ (by omega)).keep c).delay (by omega) (by omega)
      · rw [show l = l/2*2+1 by omega]; exact pc _ (by omega)

#print axioms boundaries
#print axioms localPrefixes
end Carry
