import FiniteGram

/-!
A variance bound for complex arrays whose row correlations
vanish outside a diagonal band.
-/
noncomputable section
namespace Thin251
open Finset
variable {κ : Type*}

theorem conjugate_gram (J : Finset κ) (z : ℕ → κ → ℂ) (i j : ℕ) :
    gram J z i j = starRingEnd ℂ (gram J z j i) := by
  simp only [gram,map_sum,map_mul,Complex.conj_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem banded_energy (S : Finset ℕ) (J : Finset κ) (z : ℕ → κ → ℂ) (D : ℕ)
    (unit : ∀ i ∈ S, ∀ x ∈ J, ‖z i x‖ ≤ 2)
    (far : ∀ i ∈ S, ∀ j ∈ S, i+D < j → gram J z i j = 0) :
    (∑ x ∈ J, ‖∑ i ∈ S, z i x‖^2) ≤ S.card * (2*D+1:ℝ) * J.card * 4 := by
  have each (i : ℕ) (hi : i ∈ S) :
      (∑ j ∈ S, (gram J z i j).re) ≤ (2*D+1:ℝ) * (J.card * (2:ℝ)^2) := by
    let near := Icc (i-D) (i+D)
    have cap : (near.card:ℝ) ≤ 2*D+1 := by
      exact_mod_cast (show near.card ≤ 2*D+1 by unfold near; rw [Nat.card_Icc]; omega)
    calc
      _ ≤ ∑ j ∈ S, if j ∈ near then (J.card:ℝ)*2^2 else 0 := by
        apply sum_le_sum
        intro j hj
        by_cases h : j ∈ near
        · rw [if_pos h]
          exact (Complex.re_le_norm _).trans (gram_le J z (by norm_num) (unit i hi) (unit j hj))
        · rw [if_neg h]
          have e : gram J z i j = 0 := by
            have b : i+D < j ∨ j+D < i := by
              simp only [near,mem_Icc] at h
              omega
            rcases b with b|b
            · exact far i hi j hj b
            · rw [conjugate_gram,far j hj i hi b,map_zero]
          rw [e,Complex.zero_re]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.cast_le.mpr (card_le_card (show S.filter
          (fun j => j ∈ near) ⊆ near from fun _ h => (mem_filter.mp h).2))) cap
  rw [energy]
  apply (sum_le_sum each).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

end Thin251
#print axioms Thin251.conjugate_gram
#print axioms Thin251.banded_energy
