import ShiftFilter

/-!
After adding a new node, all but one spacing factor cancel.
A weighted branch costs a single reciprocal distance. No determinant
or inverse Gram matrix is used.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι Ω : Type*}

theorem spacing_pos (a : ι → ℂ) (i : ι) (L : List ι) (apart : ∀ j ∈ L, a i ≠ a j) :
    0 < spacing a i L := by
  induction L with
  | nil => exact zero_lt_one
  | cons j L ih =>
    rw [spacing]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (apart j (by simp))))
      (ih (fun _ h => apart _ (by simp [h])))

theorem filter_bound (τ : Ω → Ω) (a : ι → ℂ) (i : ι) (g : Ω → ℂ)
    (L : List ι) (unit : ∀ j ∈ L, ‖a j‖ = 1)
    (apart : ∀ j ∈ L, a i ≠ a j)
    (B : ℝ) (small : ∀ x, ‖g x‖ ≤ B) (x : Ω) :
    ‖select τ a i g L x‖ * spacing a i L ≤ 2^L.length * B := by
  induction L generalizing x with
  | nil => simpa [select,spacing] using small x
  | cons j L ih =>
    have h : ‖a i-a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (apart j (by simp)))
    have nt : ∀ k ∈ L, a i ≠ a k := fun _ hk => apart _ (by simp [hk])
    have tu : ∀ k ∈ L, ‖a k‖ = 1 := fun _ hk => unit _ (by simp [hk])
    rw [select,spacing,norm_div,← mul_assoc,div_mul_cancel₀ _ h]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (spacing_pos a i L nt).le).trans ?_
    rw [norm_mul,unit j (by simp),one_mul,add_mul,List.length_cons,pow_succ',mul_assoc,two_mul]
    exact add_le_add (ih tu nt _) (ih tu nt _)

theorem weighted_branches (a : ι → ℂ) (i : ι) (L : List ι) (S : Finset ι)
    (apart : ∀ j ∈ L, a i ≠ a j) (fresh : ∀ u ∈ S, a u ≠ a i)
    (err : ι → ℝ) (B : ℝ) (base : 0 ≤ B)
    (charge : ∀ u ∈ S, err u ≤ B / spacing a u (i::L)) :
    spacing a i L * (∑ u ∈ S, ‖scalar a i u L‖ * err u) ≤
      ∑ u ∈ S, B / ‖a u-a i‖ := by
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  rw [← mul_assoc,mul_comm (spacing _ _ _),scalar_cost a i u L apart]
  have pos : 0 < ‖a u-a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fresh u hu))
  have sp : 0 ≤ spacing a u L := by
    clear charge
    induction L with
    | nil => exact zero_le_one
    | cons j L ih =>
      rw [spacing]
      exact mul_nonneg (norm_nonneg _) (ih (fun _ h => apart _ (by simp [h])))
  by_cases h : spacing a u L = 0
  · rw [h,zero_mul]
    exact div_nonneg base pos.le
  · refine (mul_le_mul_of_nonneg_left (charge u hu) sp).trans_eq ?_
    rw [spacing]
    field_simp

end Bridge251
#print axioms Bridge251.spacing_pos
#print axioms Bridge251.filter_bound
#print axioms Bridge251.weighted_branches
