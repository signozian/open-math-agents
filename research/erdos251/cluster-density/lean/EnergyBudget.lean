import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Relative entropy controls the cost of selecting rows with many
surviving sites. The statements are finite and allow zero masses.
-/
noncomputable section
namespace Density251
open Finset Real

theorem price (w t : ℝ) (hw : 0 ≤ w) :
    w*t ≤ w*log w + exp t - w := by
  rcases hw.eq_or_lt with h|h
  · simp [← h, (exp_pos t).le]
  have up := log_le_sub_one_of_pos (div_pos (exp_pos t) h)
  rw [log_div (exp_pos t).ne' h.ne',log_exp] at up
  have e := (le_div_iff₀ h).mp (show t-log w+1 ≤ exp t/w by linarith)
  linarith

variable {Ω : Type*} [Fintype Ω]

theorem entropy_bound (μ w k : Ω → ℝ) (t r E : ℝ)
    (mass : (∑ i, μ i * w i) = 1) (pos : ∀ i, 0 ≤ μ i) (good : ∀ i, 0 ≤ w i)
    (cap : (∑ i, μ i * (w i * log (w i))) ≤ E)
    (mgf : (∑ i, μ i * exp (t*k i)) ≤ exp r) :
    t * (∑ i, μ i * (w i * k i)) ≤ E+r := by
  have avg : (∑ i, μ i * exp (t*k i-r)) ≤ 1 := by
    simp_rw [exp_sub,← mul_div_assoc]
    rw [← sum_div,div_le_one (exp_pos _)]
    exact mgf
  have one (i : Ω) :
      t*(μ i*(w i*k i))-r*(μ i*w i) ≤
        μ i*(w i*log (w i)) + μ i*exp (t*k i-r) - μ i*w i := by
    have e := mul_le_mul_of_nonneg_left (price (w i) (t*k i-r) (good i)) (pos i)
    linarith only [e]
  have up := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,mass] at up
  linarith only [up,cap,avg]

theorem tilted_count (μ w k y : Ω → ℝ) (t r E A B : ℝ) (ht : 0 < t) (hb : 0 ≤ B)
    (mass : (∑ i, μ i * w i) = 1) (pos : ∀ i, 0 ≤ μ i) (good : ∀ i, 0 ≤ w i)
    (cap : (∑ i, μ i * (w i * log (w i))) ≤ E)
    (mgf : (∑ i, μ i * exp (t*k i)) ≤ exp r)
    (localBound : (∑ i, μ i * (w i * y i)) ≤ ∑ i, μ i * (w i * (A+B*k i))) :
    (∑ i, μ i * (w i * y i)) ≤ A+B*((E+r)/t) := by
  have up := entropy_bound μ w k t r E mass pos good cap mgf
  have cond : (∑ i, μ i * (w i * k i)) ≤ (E+r)/t := by
    rw [le_div_iff₀ ht,mul_comm]
    exact up
  refine localBound.trans ?_
  calc
    _ = A*(∑ i, μ i*w i)+B*(∑ i, μ i*(w i*k i)) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by rw [mass,mul_one]; exact add_le_add_right (mul_le_mul_of_nonneg_left cond hb) _

end Density251
#print axioms Density251.entropy_bound
#print axioms Density251.tilted_count
