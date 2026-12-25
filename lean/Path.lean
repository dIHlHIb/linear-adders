import Budget

namespace Carry

/- Relative to D both factors are early. Both evaluations are available
at time r, so a whole term including a product fits at time r+1. -/
def Summary {n : Nat} (G : Net n) (D r : Nat) (u : Block) :=
  (∀ b, Ready G (u.factor b) D) ∧ (∀ z, Ready G (u.run (K z)) (D+r))

def Prepared {n : Nat} (G : Net n) (D r : Nat) (f : Nat → Block) (i m : Nat) :=
  ∀ j, j < m → Summary G D r (f (i+j))

variable {n : Nat} {G H : Net n} {f : Nat → Block} {D r i m d c : Nat}

theorem Prepared.keep (p : Prepared G D r f i m) (g : Grow G H c) : Prepared H D r f i m :=
  fun j hj => ⟨fun b => g.keep ((p j hj).1 b),fun z => g.keep ((p j hj).2 z)⟩

theorem Prepared.low {l : Nat} (p : Prepared G D r f i m) (h : l ≤ m) :
    Prepared G D r f i l := fun j hj => p j (by omega)

theorem Prepared.high {k l : Nat} (p : Prepared G D r f i m) (h : k + l ≤ m) :
    Prepared G D r f (i+k) l := by
  intro j hj
  rw [Nat.add_assoc]
  exact p _ (by omega)

theorem factors (p : Prepared G D r f i m) (b : Bool) :
    ∃ ps, ps.length = m ∧ AtTime G D 0 ps ∧ fold (!b) ps = (segment f i m).factor b := by
  induction m with
  | zero => exact ⟨[],rfl,by simp [AtTime],rfl⟩
  | succ m ih =>
    obtain ⟨xs,len,t,eq⟩ := ih (p.low (by omega))
    refine ⟨(f (i+m)).factor b :: xs,by simp [len],?_,?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|hx
      · exact .leaf ((p m (by omega)).1 b)
      · exact t _ hx
    · rw [fold,eq,segment]; rfl

/- Expand a short path. ps holds just the factors of the already
peeled high blocks. The last term uses the actual incoming bit z. -/
theorem expand (p : Prepared G D r f i m) (pos : 0 < m) (b z : Bool)
    {ps : List Signal} (early : AtTime G D 0 ps) (small : ps.length + m ≤ 2^r) :
    ∃ ys, ys.length = m ∧ AtTime G D (r+1) ys ∧
      fold b ys = op (!b) (fold (!b) ps) ((segment f i m).run (K z)) := by
  induction m generalizing ps with
  | zero => omega
  | succ m ih =>
    have prod : Tree G D (fold (!b) ps) r := by
      simpa using balanced (d := r) (!b) early (by omega)
    have gen (v : Bool) := Tree.leaf (D := D) (d := r) ((p m (by omega)).2 v)
    by_cases last : m = 0
    · subst m
      rw [singleton]
      refine ⟨[op (!b) (fold (!b) ps) ((f i).run (K z))],rfl,?_,by simp [fold,rightId]⟩
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact .node _ prod (gen z)
    · let v := f (i+m)
      have cheap : AtTime G D 0 (v.factor b :: ps) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact .leaf ((p m (by omega)).1 b)
        · exact early _ h
      obtain ⟨ys,len,t,eq⟩ := ih (p.low (by omega)) (by omega) cheap (by simp; omega)
      refine ⟨op (!b) (fold (!b) ps) (v.run (K b)) :: ys,by simp [len],?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact .node _ prod (gen b)
        · exact t _ h
      · rw [fold,eq,fold,comm (!b) (v.factor b),assoc,segment]
        change _ = op (!b) _ (v.run _)
        rw [v.law b ((segment f i m).run (K z)),distribute]


/- A variant of the weighted lemma. R = 2^(r+1), B_d = R + 8d.
We keep the incoming bit and the outer operation independent, so there
is no oddness condition on the number of whole blocks in a cut. -/
theorem weighted (p : Prepared G D r f i m) (pos : 0 < m) (b z : Bool)
    {xs : List Signal} (early : AtTime G D 0 xs) (rate : 8*d ≤ 2^(r+1))
    (fit : xs.length + (2^(r+1) + 8*d)*m ≤ 2^d) :
    Tree G D (op b (fold b xs) ((segment f i m).run (K z))) d := by
  induction d generalizing i m b z xs with
  | zero =>
    have := Nat.two_pow_pos r
    rw [Nat.pow_zero,Nat.pow_succ] at fit
    have one := Nat.le_mul_of_pos_right (2^r*2+8*0) pos
    omega
  | succ d ih =>
    by_cases small : m ≤ 2^r
    · obtain ⟨ys,len,t,eq⟩ := expand p pos b z (ps := []) (by simp [AtTime]) (by simpa)
      rw [fold,leftId] at eq
      rw [← eq]
      rw [Nat.add_mul] at fit
      have le : r+1 ≤ d+1 := by
        apply Nat.le_of_not_gt
        intro bad
        have bound := Nat.pow_le_pow_right (by decide : 2 > 0) (show d+1 ≤ r by omega)
        have big := Nat.le_mul_of_pos_right (2^(r+1)) pos
        have := Nat.two_pow_pos r
        rw [Nat.pow_succ] at big
        rw [Nat.pow_succ 2 r] at fit
        omega
      exact pack b early t le (by rw [len]; omega)
    · let B := 2^(r+1)+8*d
      have cap : xs.length + (B+8)*m ≤ 2*(2^d) := by
        rw [Nat.pow_succ] at fit
        rw [show B+8 = 2^(r+1)+8*(d+1) by unfold B; omega,Nat.mul_comm 2]
        exact fit
      have rate' : 8*d ≤ 2^(r+1) := by omega
      have lo : 0 < B := by unfold B; have := Nat.two_pow_pos (r+1); omega
      by_cases easy : 2^d ≤ xs.length ∨ B*m ≤ 2^d
      · rw [foldCut b xs (2^d),assoc]
        refine .node b ?_ (ih p pos b z (early.drop _) rate' ?_)
        · simpa using balanced (d := d) b (early.take (2^d)) (by simp; omega)
        · change (xs.drop _).length + B*m ≤ _
          rw [List.length_drop]
          rw [Nat.add_mul] at cap
          omega
      · have room : B ≤ 7*m := by
          unfold B
          rw [Nat.pow_succ] at rate' ⊢
          omega
        obtain ⟨k,kp,km,hk,hl⟩ := cut lo room cap (by omega) (by omega)
        let l := m-k
        have eq : l+k = m := Nat.sub_add_cancel (Nat.le_of_lt km)
        have high := p.high (show l+k ≤ m by omega)
        obtain ⟨ps,len,t,fac⟩ := factors high b
        have left := ih high kp b b early rate' hk
        have right := ih (p.low (show l ≤ m by omega)) (show 0 < l by omega)
          (!b) z t rate' (by rw [len]; exact hl)
        rw [fac] at right
        have split : segment f i m = join (segment f i l) (segment f (i+l) k) :=
          eq ▸ splitSegment f i l k
        rw [split]
        change Tree _ _ (op b _ ((segment f (i+l) k).run ((segment f i l).run (K z)))) _
        rw [(segment f (i+l) k).law b ((segment f i l).run (K z)),← assoc]
        exact .node _ left right

theorem oneOutput {j : Nat} (p : Prepared G D r f i (2^j))
    (rate : 8*(r+1+1+j) ≤ 2^(r+1)) :
    ∃ H, Grow G H (2^j * (2*2^(r+1))) ∧
      Ready H ((segment f i (2^j)).run (K false)) (D+(r+1+1+j)) := by
  have cap : ([] : List Signal).length + (2^(r+1)+8*(r+1+1+j))*2^j ≤ 2^(r+1+1+j) := by
    rw [Nat.pow_add 2 (r+1+1) j,Nat.pow_succ 2 (r+1),List.length_nil,Nat.zero_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have t := weighted p (Nat.two_pow_pos _) false false (xs := []) (by simp [AtTime]) rate cap
  rw [fold,leftId] at t
  obtain ⟨H,g,h⟩ := t.realize
  refine ⟨H,g.allow ?_,h⟩
  rw [Nat.pow_add 2 (r+1+1) j,Nat.pow_succ 2 (r+1),Nat.mul_comm (2^j),Nat.mul_comm 2]
  omega

#print axioms weighted
#print axioms oneOutput
end Carry
