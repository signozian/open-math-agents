import CirclePhase

/-!
A real score for an arbitrarily chosen partition of the ranks.
Orientation is chosen separately for each independent reference law.
-/
noncomputable section
namespace Bridge251
open Finset

def align (z : ℂ) := starRingEnd ℂ z / (‖z‖:ℂ)

theorem aligned (z : ℂ) : ‖align z‖ ≤ 1 ∧ (align z * z).re = ‖z‖ := by
  by_cases e : z = 0
  · simp [e,align]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr e
  have hc : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hn
  constructor
  · rw [align,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self hn]
  · rw [align,div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ hc,
      Complex.ofReal_re]

def score (a X Y : ℂ) := (a * (X-Y)).re

theorem reference (u v : ℂ) : ‖u‖ - ‖v‖ ≤ score (align u) u v := by
  rw [score,mul_sub,Complex.sub_re,(aligned u).2]
  have h := Complex.re_le_norm (align u * v)
  rw [norm_mul] at h
  exact sub_le_sub_left (h.trans (mul_le_of_le_one_left (norm_nonneg _) (aligned u).1)) _

theorem close_score (a X Y F : ℂ) (err : ℝ)
    (ha : ‖a‖ ≤ 1) (hx : ‖X‖ ≤ 1) (he : ‖X*F - Y‖ ≤ err) :
    score a X Y ≤ err + ‖F-1‖ := by
  have split : X-Y = X*F-Y - X*(F-1) := by ring
  unfold score
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
  rw [split]
  refine (norm_sub_le _ _).trans (add_le_add he ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem mean_score {ι : Type*} (S : Finset ι) (w : ι → ℝ) (X Y : ι → ℂ) (a : ℂ) :
    ∑ i ∈ S, w i * score a (X i) (Y i) =
      score a (∑ i ∈ S, (w i:ℂ) * X i) (∑ i ∈ S, (w i:ℂ) * Y i) := by
  unfold score
  rw [← sum_sub_distrib,mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,mul_left_comm,Complex.re_ofReal_mul]

end Bridge251
#print axioms Bridge251.aligned
#print axioms Bridge251.reference
#print axioms Bridge251.close_score
#print axioms Bridge251.mean_score
