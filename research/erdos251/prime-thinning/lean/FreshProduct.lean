import PairAttenuation

/-!
A finite product after linearizing the variation of a phase.
The error is uniform on the fresh coordinates.
-/
noncomputable section
namespace Thin251
open Finset Report251

theorem mean_diff {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {a b : Ω → ℂ} {δ : ℝ} (h : ∀ x, ‖a x - b x‖ ≤ δ) :
    ‖expectC a - expectC b‖ ≤ δ := by
  rw [expectC,expectC,← mul_sub,← sum_sub_distrib,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (share_pos _)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun x _ => h x)) (share_pos _).le).trans_eq (avg_const _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def separation (z : (i : ι) → T i → ℂ) (u v : Row T) (i : ι) :=
  share (T i) * (‖z i (u i)-z i (v i)‖^2/4)

theorem fresh_product (z : (i : ι) → T i → ℂ) (u v : Row T) (ne : ∀ i, u i ≠ v i)
    (unit : ∀ i a, ‖z i a‖ = 1)
    (f : Row T → ℂ) (b : ℂ) (hb : ‖b‖ = 1) (δ : ℝ)
    (approx : ∀ a, ‖f a - b * ∏ i, z i (a i)‖ ≤ δ) :
    ‖expectC f‖ ≤ δ + Real.exp (-(∑ i, separation z u v i)) := by
  have h (i : ι) : ‖expectC (z i)‖ ≤ Real.exp (-separation z u v i) := by
    refine (mean_pair (z i) (unit i) (ne i)).trans ?_
    have g := Real.add_one_le_exp (-separation z u v i)
    unfold separation at *
    linarith
  refine (norm_le_norm_sub_add (expectC f)
    (expectC (fun a : Row T => b * ∏ i, z i (a i)))).trans (add_le_add (mean_diff approx) ?_)
  have e : expectC (fun a : Row T => b * ∏ i, z i (a i)) =
      b * ∏ i, expectC (z i) := by
    rw [← factorC,expectC,expectC,← mul_sum,mul_left_comm]
  rw [e,norm_mul,hb,one_mul,norm_prod,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _

end Thin251
#print axioms Thin251.mean_diff
#print axioms Thin251.fresh_product
