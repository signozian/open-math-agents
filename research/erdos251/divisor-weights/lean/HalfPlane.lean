import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
The growth exponent of a finite product adds. For finite linear
combinations a common bound on the exponents suffices. The last theorem
replaces an arbitrary growth constant by the boundary norm.
-/
noncomputable section
namespace Divisor251
open Filter Asymptotics Bornology
open scoped Filter Topology

structure Growth (F : ℂ → ℂ) (r : ℝ) : Prop where
  regular : DiffContOnCl ℂ F {z | 0 < z.re}
  estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ C * Real.exp (r*z.re)

namespace Growth
variable {F H : ℂ → ℂ} {r b : ℝ}

theorem const (a : ℂ) : Growth (fun _ => a) 0 :=
  ⟨diffContOnCl_const, ‖a‖, norm_nonneg _, fun z _ => by simp⟩

theorem mono (hf : Growth F r) (hb : r ≤ b) : Growth F b := by
  obtain ⟨C,hC,h⟩ := hf.estimate
  refine ⟨hf.regular, C, hC, fun z hz => (h z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb hz)) hC

theorem mul (hf : Growth F r) (hh : Growth H b) :
    Growth (fun z => F z * H z) (r+b) := by
  obtain ⟨C,hC,h⟩ := hf.estimate
  obtain ⟨D,hD,k⟩ := hh.estimate
  refine ⟨hf.regular.smul hh.regular, C*D, mul_nonneg hC hD, ?_⟩
  intro z hz
  rw [norm_mul,add_mul,Real.exp_add,mul_mul_mul_comm C D]
  exact mul_le_mul (h z hz) (k z hz) (norm_nonneg _) (by positivity)

theorem scale (a : ℂ) (hf : Growth F r) : Growth (fun z => a*F z) r := by
  simpa only [zero_add] using (const a).mul hf

theorem add (hf : Growth F r) (hh : Growth H r) :
    Growth (fun z => F z + H z) r := by
  obtain ⟨C,hC,h⟩ := hf.estimate
  obtain ⟨D,hD,k⟩ := hh.estimate
  refine ⟨hf.regular.add hh.regular, C+D, add_nonneg hC hD, ?_⟩
  intro z hz
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h z hz) (k z hz))

variable {ι : Type*}

theorem sum (s : Finset ι) (G : ι → ℂ → ℂ) (hr : 0 ≤ r)
    (h : ∀ i ∈ s, Growth (G i) r) :
    Growth (fun z => ∑ i ∈ s, G i z) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const 0).mono hr
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem prod (s : Finset ι) (G : ι → ℂ → ℂ) (v : ι → ℝ)
    (h : ∀ i ∈ s, Growth (G i) (v i)) :
    Growth (fun z => ∏ i ∈ s, G i z) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem half_plane (hf : Growth F r)
    (boundary : ∀ y : ℝ, ‖F (y * Complex.I)‖ ≤ b)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖F z‖ ≤ b * Real.exp (r*z.re) := by
  obtain ⟨C,_,hC⟩ := hf.estimate
  let f (z : ℂ) := Complex.exp ((↑(-r) : ℂ) * z) * F z
  have hd : DiffContOnCl ℂ f {z | 0 < z.re} :=
    ((differentiable_id.const_mul (↑(-r) : ℂ)).cexp.diffContOnCl).smul hf.regular
  have hnorm (w : ℂ) : ‖f w‖ = ‖F w‖ / Real.exp (r*w.re) := by
    rw [show f w = _ from rfl, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul,
      neg_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
  have bounded (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ C := by
    rw [hnorm, div_le_iff₀ (Real.exp_pos _)]
    exact hC w hw
  have aim : ‖f z‖ ≤ b := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hd ?_ ?_ ?_ hz
    · refine ⟨0, by norm_num, 0, IsBigO.of_bound C ?_⟩
      refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
      simpa using bounded w (le_of_lt hw)
    · apply isBoundedUnder_of_eventually_le (a := C)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact bounded x (by simpa)
    · intro y
      rw [hnorm]
      simpa using boundary y
  rwa [hnorm, div_le_iff₀ (Real.exp_pos _)] at aim

theorem slope (hf : Growth F r) (value : F 0 = 1)
    (boundary : ∀ y : ℝ, ‖F (y * Complex.I)‖ ≤ 1)
    {d : ℝ} (hd : HasDerivAt F (↑d) 0) : d ≤ r := by
  have h : HasDerivAt (fun x : ℝ => (F x).re) d 0 := by
    rw [← Complex.ofReal_zero] at hd
    simpa using hd.real_of_complex
  have v : HasDerivAt (fun x : ℝ => Real.exp (r*x)) r 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul r).exp
  apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp v).2
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have base := (Complex.re_le_norm (F x)).trans
    (hf.half_plane boundary (z := x) (by simpa using hx.le))
  simp only [slope_def_field,sub_zero,Complex.ofReal_zero,value,Complex.one_re,
    mul_zero,Real.exp_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub (by simpa using base) le_rfl) hx.le

end Growth
end Divisor251

#print axioms Divisor251.Growth.half_plane
#print axioms Divisor251.Growth.slope
