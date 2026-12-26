import Mathlib.Tactic

/-!
A finite exponential bound. In the two arithmetic applications the
mean of the product is estimated by different orthogonality arguments.
-/
noncomputable section
namespace Thin251
open Finset

theorem exp_factor (u : ℝ) (hu : -(1/2) ≤ u) :
    Real.exp (u-2*u^2) ≤ 1+u := by
  rw [show u-2*u^2 = -(-u+2*u^2) by ring,Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have low : 0 ≤ 1+u := by linarith
  have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u+2*u^2)) low
  apply le_trans _ t
  nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)]

variable {ι κ : Type*}

theorem prod_lower (S : Finset ι) (w : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ S, |w i| ≤ 1) (ha : 0 ≤ a) (hs : a ≤ 1/2) :
    Real.exp (a*(∑ i ∈ S, w i) - 2*S.card*a^2) ≤ ∏ i ∈ S, (1+a*w i) := by
  have e : a*(∑ i ∈ S, w i) - 2*S.card*a^2 = ∑ i ∈ S, (a*w i - 2*a^2) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  rw [e,Real.exp_sum]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro i hi
  have small : |a*w i| ≤ a := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hw _ hi)
  have p := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs] at p
  exact (Real.exp_le_exp.mpr (by linarith only [p])).trans
    (exp_factor (a*w i) (by linarith [(abs_le.mp small).1]))

theorem riesz_count (S : Finset ι) (J E : Finset κ) (f : ι → κ → ℝ)
    (a T : ℝ) (sub : E ⊆ J)
    (small : ∀ x ∈ J, ∀ i ∈ S, |f i x| ≤ 1)
    (large : ∀ x ∈ E, T ≤ ∑ i ∈ S, f i x)
    (ha : 0 ≤ a) (hs : a ≤ 1/2) :
    E.card * Real.exp (a*T - 2*S.card*a^2) ≤
      ∑ x ∈ J, ∏ i ∈ S, (1+a*f i x) := by
  let p (x : κ) := ∏ i ∈ S, (1+a*f i x)
  have low (x : κ) (hx : x ∈ J) :
      Real.exp (a*(∑ i ∈ S, f i x) - 2*S.card*a^2) ≤ p x :=
    prod_lower _ _ _ (small x hx) ha hs
  have h (x : κ) (hx : x ∈ E) : Real.exp (a*T - 2*S.card*a^2) ≤ p x :=
    (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left (large x hx) ha) le_rfl)).trans
      (low x (sub hx))
  have t := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at t
  exact t.trans (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ =>
    (Real.exp_pos _).le.trans (low x hx)))

end Thin251
#print axioms Thin251.exp_factor
#print axioms Thin251.prod_lower
#print axioms Thin251.riesz_count
