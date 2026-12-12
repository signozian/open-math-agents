import HankelBuild

/-!
Summation by parts for the successive survival variables. The second
estimate shows exactly how much of the gain is needed to absorb the
centered correction and the quadratic remainder.
-/
noncomputable section
namespace Hankel251
open Finset
open scoped ComplexConjugate

theorem wave_zero (d : ℕ) (v : ℕ → ℝ) (δ : ℝ) : wave d v δ 0 = 1 := by
  simp [wave,poly]

theorem wave_boundary (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (vd : v d = 0) (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (small : Strict d (embed b)) (δ : ℝ) (hd : 0 ≤ δ)
    (x : ℝ) : ‖wave d v δ (x * Complex.I)‖ = 1 := by
  have n := no_pole d b v out vd solve small δ hd
    (z := x*Complex.I) (by simp)
  have e : poly d v (Complex.exp (-(δ * ((x:ℂ)*Complex.I)))) =
      conj (poly d v (Complex.exp (δ * ((x:ℂ)*Complex.I)))) := by
    simp [poly,← Complex.exp_conj]
  rw [wave,norm_div,e,Complex.norm_conj]
  rw [e] at n
  exact div_self (norm_ne_zero_iff.mpr (fun bad => n (by rw [bad,map_zero])))

theorem weighted_steps (N : ℕ) (u Z : ℕ → ℝ) :
    ∑ i ∈ range (N+1), u i*(Z (i+1)-Z i) =
      u N*Z (N+1)-u 0*Z 0 + ∑ i ∈ range N, (u i-u (i+1))*Z (i+1) := by
  induction N with
  | zero => simp [mul_sub]
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ _ N]; ring

theorem reciprocal_step (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (j : ℕ) :
    let u (i : ℕ) := 1/(a+c*i)
    u j - u (j+1) = c*u j*u (j+1) := by
  dsimp only
  field_simp
  push_cast
  ring

theorem pay (N : ℕ) (u Z charge : ℕ → ℝ) (c : ℝ)
    (step : ∀ i < N, u i - u (i+1) = c*u i*u (i+1))
    (charge_le : ∀ i < N, charge i ≤ c*u i*u (i+1)*Z (i+1)) :
    u N*Z (N+1)-u 0*Z 0 + ∑ i ∈ range N, charge i ≤
       ∑ i ∈ range (N+1), u i*(Z (i+1)-Z i) := by
  rw [weighted_steps]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  rw [step _ (mem_range.mp hi)]
  exact charge_le i (mem_range.mp hi)

theorem compensated_slope (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (r : ℝ) (hr : r < 1)
    (small : -(r * ∑ i ∈ range d, v i^2) ≤ ∑ i ∈ range d, applyH d b v i * v i)
    (δ main base Q cond error : ℝ) (hd : 0 ≤ δ)
    (linear : δ*(∑ i ∈ range d, ((i:ℝ)+1)*b i) = main + Q - cond)
    (cost : δ*((∑ i ∈ range d, tailH d b i^2)/(1-r)) ≤ Q + error)
    (budget : base+cond+error ≤ main) :
    2*base ≤ 2*δ*(∑ i ∈ range d, v i) := by
  have h := mul_le_mul_of_nonneg_left (slope_lower d b v out solve r hr small) hd
  linarith only [h,linear,cost,budget]

end Hankel251
#print axioms Hankel251.wave_zero
#print axioms Hankel251.wave_boundary
#print axioms Hankel251.weighted_steps
#print axioms Hankel251.reciprocal_step
#print axioms Hankel251.pay
#print axioms Hankel251.compensated_slope
