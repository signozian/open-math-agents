import FinishingMasks

/-!
The group with two omissions and all following groups together
are strictly less than half the size of a single reference family.
-/
namespace Zero251
open Finset

theorem halves (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ i, i+1 < m → 2*f (i+1) ≤ f i) :
    ∑ i ∈ range m, f i ≤ 2*f 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp; omega
    | succ m =>
      have r := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
      rw [sum_range_succ']
      have u := h 0 (by omega)
      simp only [Nat.zero_add] at r u
      omega

variable {n k b d : ℕ}

theorem Safe.binomial_step (s : Safe n k b d) {j : ℕ} (hj : j < k) :
    32*b^2*n.choose j ≤ n.choose (j+1) := by
  have hb := s.depth
  have c := s.cost
  have big : 32*b^2*k ≤ n-j := by
    have h := Nat.mul_le_mul_right k (show 1 ≤ b^2 by exact Nat.one_le_pow _ _ hb)
    have z : 32*b^2*k+j ≤ n := by nlinarith only [h,c,hj]
    omega
  have x := Nat.mul_le_mul_right (n.choose j) big
  have m := Nat.mul_le_mul_right (32*b^2*n.choose j) (show j+1 ≤ k from hj)
  apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
  rw [Nat.choose_succ_right_eq]
  nlinarith only [m,x]

theorem Safe.small_tail (s : Safe n k b d)
    (many : ∀ A ∈ sample n k d, 2 ≤ (early n A).card) :
    2*(sample n k d).card < n.choose (k-1) := by
  have h := s.many many
  have space := s.space
  have pos : 0 < n.choose (k-1) := Nat.choose_pos (by omega)
  by_cases small : k < 2
  · rw [Ico_eq_empty_of_le (by omega),sum_empty] at h
    omega
  let f (i : ℕ) := (2*b)^(2+i) * n.choose (k-(2+i))
  rw [sum_Ico_eq_sum_range] at h
  change (sample n k d).card ≤ ∑ i ∈ range (k+1-2), f i at h
  have step (i : ℕ) (hi : i+1 < k+1-2) : 2*f (i+1) ≤ f i := by
    have z := s.binomial_step (show k-(2+(i+1)) < k by omega)
    rw [show k-(2+(i+1))+1 = k-(2+i) by omega] at z
    have hb := s.depth
    have l : 2*(2*b) ≤ 32*b^2 := by nlinarith
    unfold f
    rw [← Nat.add_assoc 2 i 1,pow_succ]
    calc
      _ = (2*b)^(2+i) * (2*(2*b)*n.choose (k-(2+i+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ l).trans z)
  have q := h.trans (halves f _ step)
  have p0 := s.binomial_step (show k-2 < k by omega)
  rw [show k-2+1=k-1 by omega] at p0
  have init : 4*f 0 < n.choose (k-1) := by
    unfold f
    simp only [Nat.add_zero]
    nlinarith only [p0,pos]
  omega

end Zero251
#print axioms Zero251.halves
#print axioms Zero251.Safe.binomial_step
#print axioms Zero251.Safe.small_tail
