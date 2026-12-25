import SubsetCost

/-!
Pass from cross moments of rows chosen on particular label sets to
the cost of the averaged weight. No product assumption on the rows.
-/
noncomputable section
namespace Density251
open Finset
variable {ι Ω : Type*} [Fintype Ω] [DecidableEq ι]

theorem mixture (U : Finset ι) (k : ℕ) (kn : k ≤ U.card) (hn : 0 < U.card)
    (f : Finset ι → Ω → ℝ) (μ : Ω → ℝ) (R z : ℝ) (hr : 0 ≤ R) (hz : 0 ≤ z)
    (cross : ∀ A ∈ U.powersetCard k, ∀ B ∈ U.powersetCard k,
      (∑ i, μ i * (f A i * f B i)) ≤ R*(1+z)^(A∩B).card) :
    (∑ i, μ i * ((∑ A ∈ U.powersetCard k, f A i)/(U.card.choose k:ℝ))^2) ≤
      R * (1+(k:ℝ)/U.card*z)^k := by
  let d : ℝ := U.card.choose k
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.choose_pos kn
  let S := U.powersetCard k
  let V := (1+(k:ℝ)/U.card*z)^k
  have row (A : Finset ι) (ha : A ∈ S) :
      (∑ B ∈ S, ∑ i, μ i * (f A i * f B i)) ≤ R * (d * V) := by
    obtain ⟨au,ak⟩ := mem_powersetCard.mp ha
    have bound := overlap A U k kn hn au z hz
    rw [ak] at bound
    apply (sum_le_sum (s := S) (fun B hb => cross A ha B hb)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left bound hr
  have expand (i : Ω) : μ i * (∑ A ∈ S, f A i)^2 =
      ∑ A ∈ S, ∑ B ∈ S, μ i * (f A i * f B i) := by
    rw [sq,sum_mul_sum]
    simp_rw [mul_sum]
  change (∑ i, μ i * ((∑ A ∈ S, f A i)/d)^2) ≤ R*V
  simp_rw [div_pow,← mul_div_assoc]
  rw [← sum_div,div_le_iff₀ (pow_pos hd _)]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _A ∈ S, R * (d*V) := by
      apply sum_le_sum
      intro A h
      rw [sum_comm]
      exact row A h
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show S.card = _ from card_powersetCard k U]
      unfold d
      ring

end Density251
#print axioms Density251.mixture
