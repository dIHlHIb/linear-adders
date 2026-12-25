import Circuit

namespace Carry

def fold (b : Bool) : List Signal → Signal
  | [] => K b
  | x::xs => op b x (fold b xs)

theorem foldAppend (b : Bool) (xs ys : List Signal) :
    fold b (xs ++ ys) = op b (fold b xs) (fold b ys) := by
  induction xs with
  | nil => simp [fold,leftId]
  | cons x xs ih => simp [fold,ih,assoc]

theorem foldCut (b : Bool) (xs : List Signal) (h : Nat) :
    fold b xs = op b (fold b (xs.take h)) (fold b (xs.drop h)) := by
  rw [← foldAppend,List.take_append_drop]

variable {n : Nat} {G : Net n} {D d r e : Nat} {x : Signal}

theorem Tree.delay (t : Tree G D x d) (le : d ≤ e) : Tree G D x e := by
  induction t generalizing e with
  | leaf h => exact .leaf (h.delay (by omega))
  | node b _ _ ih jh =>
    cases e with
    | zero => omega
    | succ e => exact .node b (ih (by omega)) (jh (by omega))

def AtTime (G : Net n) (D d : Nat) (xs : List Signal) :=
  ∀ x ∈ xs, Tree G D x d

variable {xs ys : List Signal}

theorem AtTime.take (t : AtTime G D d xs) (k : Nat) : AtTime G D d (xs.take k) :=
  fun x hx => t x (List.mem_of_mem_take hx)
theorem AtTime.drop (t : AtTime G D d xs) (k : Nat) : AtTime G D d (xs.drop k) :=
  fun x hx => t x (List.mem_of_mem_drop hx)

theorem balanced (b : Bool) (fast : AtTime G D r xs) (len : xs.length ≤ 2^d) :
    Tree G D (fold b xs) (r+d) := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .leaf (constant _ _ _)
    | cons x xs =>
      have h : xs = [] := by simpa using len
      subst xs
      simp only [fold,rightId]
      exact fast _ (by simp)
  | succ d ih =>
    rw [Nat.pow_succ] at len
    rw [foldCut b xs (2^d)]
    exact .node b (ih (fast.take _) (by simp; omega)) (ih (fast.drop _) (by simp; omega))

/- Pack two arrival times. Late signals weigh 2^r. Split off one full
half of late signals if possible, otherwise take up to half in early
signals and keep all late signals in the second half. -/
theorem pack (b : Bool) (early : AtTime G D 0 xs) (late : AtTime G D r ys)
    (rd : r ≤ d) (fit : xs.length + 2^r * ys.length ≤ 2^d) :
    Tree G D (op b (fold b xs) (fold b ys)) d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le rd
  clear rd
  induction l generalizing xs ys with
  | zero =>
    rw [Nat.add_zero] at fit ⊢
    by_cases el : ys = []
    · subst ys
      rw [fold,rightId]
      simpa using balanced (d := r) b early (by omega)
    · have len : 1 ≤ ys.length := by cases ys <;> simp_all
      have big := Nat.mul_le_mul_left (2^r) len
      rw [Nat.mul_one] at big
      have zero : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have small : ys.length ≤ 1 := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
        rw [Nat.mul_one]; omega
      subst xs
      rw [fold,leftId]
      exact balanced (d := 0) b late small
  | succ l ih =>
    rw [← Nat.add_assoc, Nat.pow_succ] at fit
    by_cases large : 2^l ≤ ys.length
    · rw [foldCut b ys (2^l),comm b (fold b (ys.take _)),← assoc]
      refine .node b (ih early (late.drop _) ?_) (balanced b (late.take _) (by simp; omega))
      have big := Nat.mul_le_mul_left (2^r) large
      rw [List.length_drop,Nat.mul_sub,Nat.pow_add]
      rw [Nat.pow_add] at fit
      omega
    · rw [foldCut b xs (2^(r+l)),assoc]
      refine .node b ?_ (ih (early.drop _) late ?_)
      · simpa using balanced (d := r+l) b (early.take (2^(r+l))) (by simp; omega)
      · have sm : 2^r * ys.length ≤ 2^(r+l) := by
          rw [Nat.pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [List.length_drop]
        omega

/- B is the child rate. If neither side fits intact, k is the largest
number of high blocks fitting with the s extra signals. The parent
pays eight more units per block, covering rounding and k new factors. -/
theorem cut {B h s m : Nat} (bp : 0 < B) (enough : B ≤ 7*m)
    (cap : s+(B+8)*m ≤ 2*h) (short : s < h) (large : h < B*m) :
    ∃ k, 0 < k ∧ k < m ∧ s+B*k ≤ h ∧ k+B*(m-k) ≤ h := by
  let k := (h-s)/B
  have lower : B*k ≤ h-s := Nat.mul_div_le _ _
  have upper : h-s < B*(k+1) := by
    have eq := Nat.mod_add_div (h-s) B
    have rem := Nat.mod_lt (h-s) bp
    rw [Nat.mul_add,Nat.mul_one]
    unfold k; omega
  rw [Nat.add_mul] at cap
  rw [Nat.mul_add,Nat.mul_one] at upper
  have km : k < m := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_left B bad
    omega
  refine ⟨k,?_,km,by omega,?_⟩
  · by_cases z : k = 0
    · rw [z,Nat.mul_zero] at upper; omega
    · exact Nat.pos_of_ne_zero z
  · rw [Nat.mul_sub]; omega

end Carry
