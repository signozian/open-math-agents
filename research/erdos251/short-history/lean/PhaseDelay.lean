import PastPhase

/-!
The height at the left end of the finite word can be used at the right
end in a sum over ranks. The change is a difference of bounded potentials,
together with an explicit error for the omitted discounted gaps.
-/
noncomputable section
namespace Phase251
open Finset Remote251

def lag (a : ℝ) (k n : ℕ) := ∑ j ∈ range k, truePhase a (n-k+j+1)

def boundary (u a : ℝ) (k n : ℕ) := potential u a k n - lag a k n

def residual (a : ℝ) (k n : ℕ) := observed a k (n+1) - truePhase a (n+1-k)

theorem lag_norm (a : ℝ) (k n : ℕ) : ‖lag a k n‖ ≤ (k:ℝ) := by
  unfold lag
  apply (norm_sum_le _ _).trans
  simp

theorem boundary_norm (u a : ℝ) (hu : 1 ≤ u) (k n : ℕ) :
    ‖boundary u a k n‖ ≤ 2*k := by
  unfold boundary
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (potential_bound _ _ hu _ _) (lag_norm _ _ _))

theorem lag_move (a : ℝ) (k n : ℕ) (hk : k ≤ n) :
    lag a k (n+1) - lag a k n = truePhase a (n+1) - truePhase a (n+1-k) := by
  rw [lag,lag,← sum_sub_distrib]
  let f (j : ℕ) := truePhase a (n-k+j+1)
  calc
    _ = ∑ j ∈ range k, (f (j+1) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [show n+1-k+j+1 = n-k+(j+1)+1 by omega]
    _ = _ := by
      rw [sum_range_sub]
      unfold f
      rw [Nat.sub_add_cancel hk,Nat.add_zero,show n-k+1 = n+1-k by omega]

theorem truncated (a : ℝ) (k n : ℕ) (ha : 0 ≤ a) (hk : k ≤ n) :
    ‖residual a k n‖ ≤ 2*Real.pi * a / 2^k * G (n+1) := by
  have eq := block_identity (n+1-k) k
  rw [Nat.sub_add_cancel (by omega)] at eq
  have diff : a*(word (n+1-k) k:ℝ)/2^k - a*G (n+1-k) = -(a*G (n+1)/2^k) := by
    field_simp
    linear_combination -a * eq
  unfold residual observed truePhase
  apply (rot_bound _ _).trans
  rw [diff,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg ha (G_pos _).le) (by positivity))]
  exact le_of_eq (by ring)

theorem transfer_formula (u a : ℝ) (k n : ℕ) (hu : 1 ≤ u) (hk : k ≤ n) :
    contrast u n (transfer u a k) =
      truePhase a (n+1) - gain u a k + residual a k n +
        boundary u a k (n+1) - boundary u a k n := by
  rw [residual,forward_identity u a hu k n hk,boundary,boundary]
  linear_combination lag_move a k n hk

end Phase251
#print axioms Phase251.boundary_norm
#print axioms Phase251.truncated
#print axioms Phase251.transfer_formula
