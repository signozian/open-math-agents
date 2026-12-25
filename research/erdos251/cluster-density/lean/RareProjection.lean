import EnergyBudget

/-!
Small second moment prevents a signed detector from getting its
positive mean only from rows of exponentially small probability.
A representing law may have different underlying atoms.
-/
noncomputable section
namespace Density251
open Finset Real
variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

omit [Fintype Ω] in
theorem weighted_square (s : Finset Ω) (μ f : Ω → ℝ) (pos : ∀ i, 0 ≤ μ i) :
    (∑ i ∈ s, μ i * f i)^2 ≤ (∑ i ∈ s, μ i)*(∑ i ∈ s, μ i * f i ^ 2) := by
  have up := sum_mul_sq_le_sq_mul_sq s (fun i => √(μ i)) (fun i => √(μ i)*f i)
  simp_rw [← mul_assoc,← sq,mul_pow,sq_sqrt (pos _)] at up
  exact up

theorem rare (μ f k : Ω → ℝ) (t L E r : ℝ) (ht : 0 < t)
    (pos : ∀ i, 0 ≤ μ i) (energy : (∑ i, μ i * f i ^ 2) ≤ exp E)
    (mgf : (∑ i, μ i * exp (t*k i)) ≤ exp r) (gap : E+r < t*L) :
    (∑ i ∈ univ.filter (fun i => L ≤ k i), μ i * f i) < 1 := by
  let bad := univ.filter (fun i => L ≤ k i)
  have markov : (∑ i ∈ bad, μ i) ≤ exp (r-t*L) := by
    rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
    apply le_trans _ mgf
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := bad) (filter_subset _ _)
      (fun i _ _ => mul_nonneg (pos i) (exp_pos _).le))
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 ht.le)) (pos i)
  have sub : (∑ i ∈ bad, μ i * f i^2) ≤ exp E :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (pos i) (sq_nonneg (f i)))).trans energy
  have bound := (weighted_square bad μ f pos).trans (mul_le_mul markov sub
    (sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg _)) (exp_pos _).le)
  rw [← exp_add] at bound
  have small : exp (r - t*L + E) < 1 := by rw [exp_lt_one_iff]; linarith
  have strict := bound.trans_lt small
  change (∑ i ∈ bad, μ i * f i) < 1
  nlinarith only [strict,sq_nonneg ((∑ i ∈ bad, μ i * f i)-1)]

theorem signed_projection (μ f k : Ω → ℝ) (ν g l : Ξ → ℝ)
    (t L E r : ℝ) (ht : 0 < t) (gap : E+r < t*L)
    (mass : (∑ i, μ i * f i) = 1)
    (pos : ∀ i, 0 ≤ μ i) (positive : ∀ i, 0 ≤ ν i)
    (energy : (∑ i, μ i * f i ^ 2) ≤ exp E)
    (mgf : (∑ i, μ i * exp (t*k i)) ≤ exp r)
    (same : (∑ i ∈ univ.filter (fun i => L ≤ k i), μ i * f i) +
      (∑ i ∈ univ.filter (fun i => l i < L), ν i * g i) = ∑ i, μ i * f i) :
    ∃ i : Ξ, 0 < ν i ∧ l i < L ∧ 0 < g i := by
  have tiny := rare μ f k t L E r ht pos energy mgf gap
  rw [mass] at same
  by_contra! none
  have nonpos : (∑ i ∈ univ.filter (fun i => l i < L), ν i * g i) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    rcases (positive i).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (none i h (mem_filter.mp hi).2)
  linarith

end Density251
#print axioms Density251.weighted_square
#print axioms Density251.rare
#print axioms Density251.signed_projection
