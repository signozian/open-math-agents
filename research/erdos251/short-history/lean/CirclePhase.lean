import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-!
Elementary phase identities and the geometric progression that is used
to compare an observation at a prime with its mean on the preceding gap.
-/
noncomputable section
namespace Phase251
open Finset

def rot (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x:ℝ):ℂ) * Complex.I)

@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]

@[simp] theorem rot_unit (x : ℝ) : ‖rot x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  rw [rot,rot,rot,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rot_int (n : ℤ) : rot n = 1 := by
  rw [rot,← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H2.R2.H1.R1.H1.lean#L893-L897 (via LTS Wiki)
theorem rot_bound (x y : ℝ) : ‖rot x - rot y‖ ≤ 2 * Real.pi * |x-y| := by
  have up := (lipschitzWith_circleMap 0 1).dist_le_mul (2*Real.pi*x) (2*Real.pi*y)
  rw [dist_eq_norm, Real.dist_eq,← mul_sub, abs_mul,
    abs_of_pos (show 0 < 2*Real.pi by positivity)] at up
  simpa [rot,circleMap] using up

theorem backwards_sum (u : ℂ) (x : ℝ) (n : ℕ) :
    (1-rot (-x)) * (∑ i ∈ range n, u * rot (x * (i+1:ℝ))) =
       u * rot (x*n) - u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have step : rot (-x) * rot (x*(n+1:ℝ)) = rot (x*n) := by
      rw [← rot_add]
      congr 1
      ring
    linear_combination -u * step

def factor (G x : ℝ) : ℂ := (G:ℂ) * (1 - rot (-x))
def response (G x : ℝ) : ℂ := (1-factor G x)⁻¹

theorem factor_lower (G x : ℝ) (h : 1 ≤ G) : 1 ≤ ‖1-factor G x‖ := by
  have low : ‖(G:ℂ) * rot (-x)‖ - ‖((G-1:ℝ):ℂ)‖ ≤
      ‖(G:ℂ) * rot (-x) - ((G-1:ℝ):ℂ)‖ := norm_sub_norm_le _ _
  rw [norm_mul,rot_unit,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ G),
    abs_of_nonneg (sub_nonneg.mpr h)] at low
  rw [show 1-factor G x = (G:ℂ) * rot (-x)-((G-1:ℝ):ℂ) by
    unfold factor; push_cast; ring]
  linarith

theorem factor_ne (G x : ℝ) (h : 1 ≤ G) : 1-factor G x ≠ 0 := by
  intro e
  have z := factor_lower G x h
  rw [e,norm_zero] at z
  norm_num at z

theorem response_norm (G x : ℝ) (h : 1 ≤ G) : ‖response G x‖ ≤ 1 := by
  rw [response,norm_inv]
  exact inv_le_one_of_one_le₀ (factor_lower G x h)

end Phase251
#print axioms Phase251.rot_bound
#print axioms Phase251.backwards_sum
#print axioms Phase251.response_norm
