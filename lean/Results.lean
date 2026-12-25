import Assembly

namespace Carry

/- Two elementary bounds for absorbing small inputs. Both constants
are tight, at e = 3 and e = 1 respectively. -/
theorem absorb (e : Nat) :
    7*(e+1) ≤ 2^e + 20 ∧ 2*(e+1) ≤ 2^e + 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    have ge : 3 ≤ e ∨ e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases ge with h|rfl|rfl|rfl
    · have large : 8 ≤ 2^e := Nat.pow_le_pow_right (by decide : 2 > 0) h
      omega
    all_goals decide

theorem fee (t j : Nat) (hj : j+1 ≤ 2^t) : charge t j ≤ 395 * (2^j * width t) := by
  have eq : 2^(t+6+1) = 2^t*128 := by rw [show t+6+1=t+7 by omega,Nat.pow_add]
  have pos := Nat.two_pow_pos t
  have a := Nat.mul_le_mul hj (show 2*2^(t+6+1)+3 ≤ 259*2^t by rw [eq]; omega)
  have lim : (j+1)*(2*2^(t+6+1)+3) ≤ 259*width t := by
    rw [Nat.mul_left_comm (2^t) 259,← Nat.pow_add,← Nat.two_mul] at a
    exact a
  unfold charge
  rw [← Nat.mul_add,← Nat.mul_add,Nat.mul_left_comm 395]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sizing {n d t j : Nat} (pos : 0 < n) (hd : d = n.log2+1)
    (ht : t = d.log2+1) (hj : j = d-2*t) :
    n ≤ 2^j*width t ∧ 8*(t+6+1+1+j) ≤ 2^(t+6+1) ∧
    charge t j ≤ 3160*n ∧ deadline t j+2 ≤ d+t+22 := by
  have lower : d ≤ j+2*t := by omega
  have big : n < 2^d := by rw [hd]; exact Nat.lt_log2_self
  have q : d < 2^t := by rw [ht]; exact Nat.lt_log2_self
  have jbound : j+1 ≤ 2^t := by omega
  have abs := absorb d.log2
  have dpos : d ≠ 0 := by omega
  have dl := Nat.log2_self_le dpos
  have upper : j+2*t ≤ d+2 := by omega
  have vol : 2^j*width t ≤ 8*n := by
    unfold width
    rw [← Nat.pow_add]
    have h := Nat.pow_le_pow_right (by decide : 2 > 0) upper
    have nn := Nat.log2_self_le (show n ≠ 0 by omega)
    rw [hd,show n.log2+1+2 = n.log2+3 by omega,Nat.pow_add 2 n.log2 3] at h
    omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold width
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt big) (Nat.pow_le_pow_right (by decide) lower)
  · rw [show t+6+1=t+7 by omega,Nat.pow_add 2 t 7]
    have := Nat.lt_two_pow_self (n := t)
    omega
  · have := fee t j jbound
    omega
  · unfold deadline
    omega

/- Relate bit lengths to the two floor logarithms in the final bound. -/
theorem rounding {n : Nat} (hn : 2 ≤ n) :
    (n.log2+1) + ((n.log2+1).log2+1) + 22 ≤ n.log2 + n.log2.log2 + 25 := by
  have pos : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have bound : (n.log2+1).log2 < n.log2.log2+2 := by
    apply (Nat.log2_lt (by omega)).mpr
    have h := Nat.lt_log2_self (n := n.log2)
    rw [Nat.pow_succ 2 (n.log2.log2+1)]
    omega
  omega

theorem allCarries {n : Nat} (hn : 2 ≤ n) :
    AllCarries n (3160*n) (n.log2 + n.log2.log2 + 25) := by
  let d := n.log2+1
  let t := d.log2+1
  let j := d-2*t
  obtain ⟨room,rate,cost,time⟩ := sizing (n := n) (d := d) (t := t) (j := j)
    (by omega) rfl rfl rfl
  exact build room rate cost (Nat.le_trans time (rounding hn))

theorem oneBit : AllCarries 1 0 0 := by
  refine ⟨[],.nil,Nat.le_refl _,by simp,?_⟩
  intro i h
  have e : i = 0 := by omega
  subst i
  left
  exact ⟨0,by decide,.inr (by funext a; simp [carry,op,K])⟩

example : AllCarries 2 6320 26 := by
  have e : Nat.log2 2 = 1 := @Nat.log2_two_pow 1
  have f : Nat.log2 1 = 0 := @Nat.log2_two_pow 0
  simpa [e,f] using allCarries (n := 2) (by decide)
example : AllCarries 128 (3160*128) 34 := by
  have e : Nat.log2 128 = 7 := @Nat.log2_two_pow 7
  have f : Nat.log2 7 = 2 := by
    have lo : 2 ≤ Nat.log2 7 := (Nat.le_log2 (by decide)).mpr (by decide)
    have hi : Nat.log2 7 < 3 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  simpa [e,f] using allCarries (n := 128) (by decide)
example : carry 1 (fun _ => (true,true)) = true := rfl
example : 7*(3+1) = 2^3+20 := rfl

#print axioms absorb
#print axioms sizing
#print axioms rounding
#print axioms allCarries
#print axioms oneBit
end Carry
