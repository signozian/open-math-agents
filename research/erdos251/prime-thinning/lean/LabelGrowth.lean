import SparseSeries

/-!
A uniform logarithmic upper bound for the retained labels, deduced
from the elementary Chebyshev estimate in the pinned library.
-/
noncomputable section
namespace Thin251
open Remote251

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H2.R1.H3.lean#L11-L28 (via LTS Wiki)
-- Here the correction is absorbed into the logarithm of p+1 instead.
theorem prime_log (j : ℕ) :
    (p j:ℝ) ≤ 14*((j:ℝ)+2)*Real.log ((j:ℝ)+2) := by
  have h2 : (2:ℝ) ≤ p j := by
    exact_mod_cast (show 2 ≤ p j by
      have := Nat.add_two_le_nth_prime j
      unfold p
      omega)
  have low := Chebyshev.pi_ge (p j)
  rw [show (p j).primeCounting = j+1 from Prior.pi_nth j,
    div_le_iff₀ (Real.log_pos (by linarith : 1 < (p j:ℝ)))] at low
  push_cast at low
  have h : (p j:ℝ) + 1 ≤ 32*((j:ℝ)+2)^2 := by
    have prior : (p j:ℝ) ≤ 17*((j:ℝ)+2)^2 := Prior.nth_prime_le j
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have u : Real.log ((p j:ℝ)+1) ≤ 7*Real.log ((j:ℝ)+2) := by
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
        show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ j+2 by linarith [Nat.cast_nonneg (α := ℝ) j])]
  have v := (Real.log_le_log (by positivity : (0:ℝ) < p j)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))).trans u
  have a := mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ j+1)
  have b := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) (p j))
  linarith only [a,b,low,u]

theorem Schedule.label_log (s : Schedule) (N : ℕ) :
    (s.label (3*N):ℝ) ≤ 336*((N:ℝ)+2)*Real.log ((N:ℝ)+2) := by
  have rank := s.slow (3*N)
  have t : (s.index (3*N):ℝ) + 2 ≤ 6*((N:ℝ)+2) := by
    exact_mod_cast (show s.index (3*N) + 2 ≤ 6*(N+2) by omega)
  have u : Real.log ((s.index (3*N):ℝ)+2) ≤ 4*Real.log ((N:ℝ)+2) := by
    apply (Real.log_le_log (by positivity) (t.trans (show 6*((N:ℝ)+2) ≤
      (2:ℝ)^3*((N:ℝ)+2) by linarith [Nat.cast_nonneg (α := ℝ) N]))).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ N+2 by linarith [Nat.cast_nonneg (α := ℝ) N])]
  have v := mul_le_mul t u (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (s.index (3*N))])) (by positivity)
  apply (prime_log (s.index (3*N))).trans
  linarith only [v]

end Thin251
#print axioms Thin251.prime_log
#print axioms Thin251.Schedule.label_log
