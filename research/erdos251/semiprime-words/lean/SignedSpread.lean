import Mathlib.Tactic

/-!
Weighted concentration for signed row sums. Only an upper second moment
is needed. Negative values do not have to be removed before squaring.
-/
noncomputable section
namespace Semi251
open Finset
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

theorem pair_expansion (w : Ω → ℝ) (Y : Ω → ι → ℝ) :
    ∑ x, w x * (∑ i, Y x i)^2 = ∑ i, ∑ j, ∑ x, w x * Y x i * Y x j := by
  have e (x : Ω) : w x * (∑ i, Y x i)^2 = ∑ i, ∑ j, w x * Y x i * Y x j := by
    simp_rw [← mul_sum, ← sum_mul, ← mul_sum, sq, mul_assoc]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def risk (y m : ℝ) := 4*(y-m)^2/m^2

theorem risk_nonneg (y m : ℝ) : 0 ≤ risk y m := by
  unfold risk
  positivity

theorem risk_pass (y m : ℝ) (hm : 0 < m) (ok : risk y m < 1) : m/2 < y := by
  rw [risk,div_lt_iff₀ (by positivity : 0 < m^2)] at ok
  by_contra! low
  nlinarith [mul_nonneg (show 0 ≤ m-2*y by linarith) (show 0 ≤ 3*m-2*y by linarith)]

theorem expected_risk (w f : Ω → ℝ) (m d : ℝ) (hm : 0 < m)
    (mass : ∑ x, w x = 1) (mean : ∑ x, w x*f x = m)
    (sec : ∑ x, w x*(f x)^2 ≤ (1+d)*m^2) :
    ∑ x, w x * risk (f x) m ≤ 4*d := by
  have e (x : Ω) : w x * risk (f x) m =
      4 * (w x*(f x)^2 - w x*f x*(2*m) + w x*m^2) / m^2 := by
    unfold risk
    ring
  simp_rw [e]
  rw [← sum_div,← mul_sum,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← sum_mul,mean,mass,div_le_iff₀ (by positivity : 0 < m^2)]
  linarith only [sec]

theorem signed_risk (w : Ω → ℝ) (Y : Ω → ι → ℝ) (m d : ℝ) (hm : 0 < m)
    (mass : ∑ x, w x = 1)
    (mean : ∑ x, w x*(∑ i, Y x i) = m)
    (sec : ∑ i, ∑ j, ∑ x, w x * Y x i * Y x j ≤ (1+d)*m^2) :
    ∑ x, w x * risk (∑ i, Y x i) m ≤ 4*d := by
  rw [← pair_expansion] at sec
  exact expected_risk w _ m d hm mass mean sec

end Semi251
#print axioms Semi251.pair_expansion
#print axioms Semi251.signed_risk
