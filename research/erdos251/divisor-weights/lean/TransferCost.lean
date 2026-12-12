import ResidueKernel

/-!
Quadratic cost of transporting the positive frequencies. The coefficient
of order two comes from a signed autocorrelation of a finite array. Its
symmetric expression has the kernel min(x,y).
-/
noncomputable section
namespace Divisor251
open Finset
variable {ι : Type*} [Fintype ι]

theorem quadratic_cost (h t : ι → ℝ) (zero : ∑ i, t i * h i = 0) :
    -(∑ i, ∑ j, max (t i - t j) 0 * h i * h j) =
    ∑ i, ∑ j, min (t i) (t j) * h i * h j := by
  have E : ∀ i j, max (t i - t j) 0 + min (t i) (t j) = t i := by
    intro i j
    rcases le_total (t i) (t j) with r | r
    · rw [max_eq_right (sub_nonpos.mpr r),min_eq_left r,zero_add]
    · rw [max_eq_left (sub_nonneg.mpr r),min_eq_right r,sub_add_cancel]
  have z : (∑ i, ∑ j, max (t i - t j) 0 * h i * h j) +
      (∑ i, ∑ j, min (t i) (t j) * h i * h j) = 0 := by
    simp only [← Finset.sum_add_distrib,← add_mul, E, ← Finset.mul_sum, ← Finset.sum_mul,
      zero, zero_mul]
  exact (neg_eq_iff_add_eq_zero).mpr z

theorem remainder (u : ι → ℝ) (mass : ∑ i, u i = 1)
    (J b d : ℝ) (h : ι → ℝ) (moment : ∑ i, u i * h i = J) :
    d - ∑ i, u i*(d + (b-h i)*d^2) = (J-b)*d^2 := by
  have e (i : ι) : u i*(d + (b-h i)*d^2) =
      u i*(d+b*d^2) - u i*h i*d^2 := by ring
  simp only [e,Finset.sum_sub_distrib,← Finset.sum_mul,mass,moment]
  ring

theorem first_order_gap (h c d e : ℝ) (hp : 0 < d) (hu : 0 ≤ c*h)
    (he : e = d/(1+d*(c*h))) :
    d-(c*h)*d^2 ≤ e ∧ e ≤ d-(c*h)*d^2+2*(c*h)^2*d^3 := by
  rw [he]
  have hz : 0 < 1+d*(c*h) := by positivity
  constructor
  · rw [le_div_iff₀ hz]
    have hq : 0 ≤ (c*h)^2*d^3 := by positivity
    linarith
  · rw [div_le_iff₀ hz]
    have hq : 0 ≤ (c*h)^2*d^3*(1+2*d*(c*h)) := by positivity
    linarith

theorem transfer_envelope (u h z : ι → ℝ)
    (mass : ∑ i, u i = 1) (nonneg : ∀ i, 0 ≤ u i)
    {d C J c err : ℝ} (moment : ∑ i, u i*h i = J)
    (hcost : C + err ≤ c*J)
    (hz : ∀ i, z i ≤ d + (C + err - c*h i)*d^2) :
    ∑ i, u i * z i ≤ d := by
  have hh : ∑ i, u i * (c*h i) = c*J := by
    rw [← moment,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have v := remainder u mass (c*J) (C+err) d (fun i => c*h i) hh
  have le : 0 ≤ (c*J-(C+err))*d^2 := mul_nonneg (sub_nonneg.mpr hcost) (sq_nonneg _)
  rw [← v] at le
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hz i) (nonneg i))).trans
    (sub_nonneg.mp le)

theorem low_frequency_cancel (a u v : ℝ) (ha : 0 < a) (hu : 0 < u)
    (f : ℝ → ℝ) (h : a ≤ v) :
    f (v/u) / (v/u)^2 / u = u*f (v/u)/v^2 := by
  have hv := ha.trans_le h
  field_simp

end Divisor251

#print axioms Divisor251.quadratic_cost
#print axioms Divisor251.remainder
#print axioms Divisor251.first_order_gap
#print axioms Divisor251.transfer_envelope
#print axioms Divisor251.low_frequency_cancel
