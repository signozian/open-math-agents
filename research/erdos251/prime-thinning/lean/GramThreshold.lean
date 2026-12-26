import WeightedBlocks

/-!
The proportion of choices giving a prescribed large correlation is
small, uniformly in the common weight. This is the input to the
reverse exposure argument for a family of tests.
-/
noncomputable section
namespace Thin251
open Finset
variable {ι κ : Type*}

theorem few_choices (S : Finset ι) (J : Finset κ) (nonempty : J.Nonempty)
    (z : ι → κ → ℂ) (w : κ → ℂ) (hw : ∀ x ∈ J, ‖w x‖ ≤ 1)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 ≤ δ)
    (unit : ∀ i ∈ S, ∀ x ∈ J, ‖z i x‖ ≤ 1)
    (small : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖gram J z i j‖ ≤ δ*J.card)
    (large : ∀ i ∈ S, ε*J.card ≤ ‖∑ x ∈ J, w x * z i x‖) :
    (S.card:ℝ)*(ε^2-δ) ≤ 1 := by
  by_cases h : S.Nonempty
  · have ps : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr h
    have pj : 0 < (J.card:ℝ) := by exact_mod_cast card_pos.mpr nonempty
    have low := sum_le_sum large
    rw [sum_const,nsmul_eq_mul] at low
    have comp := (pow_le_pow_left₀ (by positivity) low 2).trans
      (weighted_blocks S J z w hw _ (by positivity) unit small)
    apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ)*(J.card:ℝ)^2 by positivity)
    linarith only [comp]
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem phase_mean_square (S : Finset ι) (J : Finset κ) (nonempty : S.Nonempty)
    (z : ι → κ → ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (unit : ∀ i ∈ S, ∀ x ∈ J, ‖z i x‖ ≤ 1)
    (small : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖gram J z i j‖ ≤ δ*J.card) :
    (∑ x ∈ J, ‖(∑ i ∈ S, z i x)/(S.card:ℂ)‖^2) ≤
      J.card * ((1:ℝ)/S.card + δ) := by
  have p : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr nonempty
  simp only [norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (total_energy S J z _ (by positivity) unit small).trans_eq ?_
  field_simp

end Thin251
#print axioms Thin251.few_choices
#print axioms Thin251.phase_mean_square
