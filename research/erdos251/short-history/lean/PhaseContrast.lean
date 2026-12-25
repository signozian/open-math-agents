import PhaseDelay

/-!
One test on the last k prime positions. The prediction using elapsed
time is linear in the tests of the shorter prefixes. The signal and
the bounds on both errors are independent of the unknown series.
-/
noncomputable section
namespace Phase251
open Finset Remote251

def test (u : ℝ) (d k : ℕ) : Rule :=
  fun n h => amp u (rate d k) * folded d k n h +
    (1:ℂ) * (-(1+amp u (rate d k)) * transfer u (rate d k) k n h +
      (1:ℂ) * transfer u (2*rate d k) k n h)

def signal (u a : ℝ) (k : ℕ) :=
  (1+amp u a)*gain u a k - gain u (2*a) k

def price (u a : ℝ) (k n : ℕ) :=
  (1+amp u a)*boundary u a k n - boundary u (2*a) k n - truePhase (2*a) n

def remainder (u a : ℝ) (k n : ℕ) :=
  residual (2*a) k n - (1+amp u a)*residual a k n

def fixedCost (u a : ℝ) (k : ℕ) := (‖1+amp u a‖+1)*(2*k:ℝ)+1

def gapCost (u a : ℝ) (k : ℕ) := (‖1+amp u a‖+2)*(2*Real.pi*a/2^k)

theorem step (u : ℝ) (d k n : ℕ) (hu : 1 ≤ u) (ok : Grid d)
    (hk : 1 ≤ k) (kn : k ≤ n) :
    contrast u n (test u d k) - signal u (rate d k) k =
      price u (rate d k) k n - price u (rate d k) k (n+1)
        + remainder u (rate d k) k n := by
  unfold test
  rw [contrast_lin u n (folded d k) (fun j h =>
        -(1+amp u (rate d k)) * transfer u (rate d k) k j h +
          (1:ℂ) * transfer u (2*rate d k) k j h),
    contrast_lin,backward_identity d k n u hu ok hk kn,
    transfer_formula u (rate d k) k n hu kn,transfer_formula u (2*rate d k) k n hu kn]
  unfold price remainder signal
  ring

theorem price_bound (u a : ℝ) (k n : ℕ) (hu : 1 ≤ u) :
    ‖price u a k n‖ ≤ fixedCost u a k := by
  unfold price fixedCost
  refine (norm_sub_le _ _).trans ?_
  rw [norm_true,add_mul ‖1+amp u a‖,one_mul]
  refine add_le_add_left ((norm_sub_le _ _).trans ?_) _
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (boundary_norm _ _ hu _ _)
    (norm_nonneg _)) (boundary_norm _ _ hu _ _)

theorem error_bound (u a : ℝ) (k n : ℕ) (ha : 0 ≤ a) (kn : k ≤ n) :
    ‖remainder u a k n‖ ≤ gapCost u a k * G (n+1) := by
  unfold remainder gapCost
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine (add_le_add (truncated (2*a) k n (by positivity) kn)
    (mul_le_mul_of_nonneg_left (truncated a k n ha kn) (norm_nonneg _))).trans_eq ?_
  ring

end Phase251
#print axioms Phase251.step
#print axioms Phase251.price_bound
#print axioms Phase251.error_bound
