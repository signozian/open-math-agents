import MaskCharacters
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
One pair of alternative omissions suffices for a quantitative
contraction. No separation of the other choices is required.
-/
noncomputable section
namespace Thin251
open Finset Report251
variable {α : Type*}

theorem two_terms {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x+y‖ ≤ 2-‖x-y‖^2/4 := by
  have p := parallelogram_law_with_norm ℂ x y
  rw [hx,hy] at p
  nlinarith [sq_nonneg (‖x+y‖-2)]

theorem one_pair (S : Finset α) (f : α → ℂ) (unit : ∀ i ∈ S, ‖f i‖ = 1)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (e : x ≠ y) :
    ‖∑ i ∈ S, f i‖ ≤ S.card - ‖f x-f y‖^2/4 := by
  classical
  have hxy : x ∈ S.erase y := mem_erase.mpr ⟨e,hx⟩
  let D := (S.erase y).erase x
  have hd : (D.card:ℝ)+2 = S.card := by
    exact_mod_cast (show D.card + 2 = S.card by
      have p : D.card + 1 = (S.erase y).card := card_erase_add_one hxy
      have t := card_erase_add_one hy
      omega)
  have sub : D ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
  have h : ‖∑ i ∈ D, f i‖ ≤ D.card := by
    apply (norm_sum_le _ _).trans_eq
    simpa using sum_congr rfl (s₁ := D) (fun i hi => unit i (sub hi))
  rw [← sum_erase_add _ f hy,← sum_erase_add _ f hxy,add_assoc]
  apply (norm_add_le _ _).trans
  change ‖∑ i ∈ D, f i‖ + ‖f x+f y‖ ≤ _
  linarith only [h,hd,two_terms (unit x hx) (unit y hy)]

theorem mean_pair [Fintype α] [Nonempty α] (f : α → ℂ) (unit : ∀ i, ‖f i‖ = 1)
    {x y : α} (e : x ≠ y) :
    ‖expectC f‖ ≤ 1-share α * (‖f x-f y‖^2/4) := by
  have a := one_pair univ f (fun i _ => unit i) (mem_univ _) (mem_univ _) e
  rw [expectC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (share_pos _)]
  apply (mul_le_mul_of_nonneg_left a (share_pos α).le).trans_eq
  rw [mul_sub,card_univ]
  have one : share α * Fintype.card α = 1 := by
    simpa [avg] using (avg_const (Ω := α) 1)
  rw [one]

end Thin251
#print axioms Thin251.two_terms
#print axioms Thin251.one_pair
#print axioms Thin251.mean_pair
