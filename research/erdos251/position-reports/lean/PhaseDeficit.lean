import MaskCharacters
import AlignedScore

/-!
Control simultaneous dyadic frequencies from a single diagonal of
conditional bit biases. Raising a character to a power of two can
increase its mean deficit by at most the square of that power.
-/
noncomputable section
namespace Report251
open Finset Bridge251

theorem one_square (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1-(z^2).re ≤ 4*(1-z.re) := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  rw [sq,Complex.mul_re]
  nlinarith [sq_nonneg (z.re-1)]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem project_mean (a : ℂ) (z : ι → ℂ) :
    avg (fun i => 1-(a*z i).re) = 1-(a*expectC z).re := by
  have one : share ι * (∑ _ : ι, (1:ℝ)) = 1 := avg_const _
  rw [avg,sum_sub_distrib,mul_sub,one,expectC,mul_left_comm a,
    Complex.re_ofReal_mul,mul_sum univ _ a,Complex.re_sum]

theorem double_deficit (z : ι → ℂ) (unit : ∀ i, ‖z i‖ = 1) :
    1-‖expectC (fun i => z i ^ 2)‖ ≤ 4*(1-‖expectC z‖) := by
  let a := align (expectC z)
  have ha : ‖a‖ ≤ 1 := (aligned _).1
  have e : (a * expectC z).re = ‖expectC z‖ := (aligned _).2
  have h (i : ι) : 1-(a^2*z i^2).re ≤ 4*(1-(a*z i).re) := by
    rw [← mul_pow]
    exact one_square _ (by rw [norm_mul,unit,mul_one]; exact ha)
  have h' := avg_mono h
  have pull (g : ι → ℝ) : avg (fun i => 4*g i) = 4*avg g := by
    rw [avg,avg,← mul_sum,mul_left_comm]
  rw [project_mean (a^2) (fun i => z i^2),pull,project_mean,e] at h'
  refine le_trans (sub_le_sub_left ?_ 1) h'
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using
    (pow_le_pow_left₀ (norm_nonneg _) ha 2))

theorem dyadic_deficit (z : ι → ℂ) (unit : ∀ i, ‖z i‖ = 1) (l : ℕ) :
    1-‖expectC (fun i => z i ^ (2^l:ℕ))‖ ≤ 4^l*(1-‖expectC z‖) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := double_deficit (fun i => z i ^ (2^l:ℕ))
      (fun i => by simp [norm_pow,unit])
    simp_rw [pow_succ (2:ℕ),pow_mul,pow_succ' (4:ℝ),mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end Report251
#print axioms Report251.double_deficit
#print axioms Report251.dyadic_deficit
