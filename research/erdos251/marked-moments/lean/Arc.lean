import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
A boundary derivative bound for an exponential times a polynomial. The
substitution is the reciprocal-coordinate version of w(1+t w)/(w+t).
-/
noncomputable section
namespace MarkedSieve
open Finset Filter Metric Set Topology

def shape (t : ℝ) (u : ℂ) := (u+t)/(1+t*u)
def arc (t : ℝ) (u : ℂ) := shape t u / u
def adjust (l t : ℝ) (u : ℂ) := Complex.exp ((l:ℂ)*t*(u-u⁻¹))
def reverseExp (l t : ℝ) (r : ℕ) (c : ℕ → ℂ) (u : ℂ) :=
  Complex.exp ((l:ℂ)*((1-(t:ℂ)^2)/(1+t*u)+t*u)) *
    ∑ i ∈ Finset.range (r+1), c i * u^(r-i) * (shape t u)^i

theorem denom {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1+(t:ℂ)*u ≠ 0 := by
  intro bad
  have x : (t:ℂ)*u = -1 := by linear_combination bad
  have ne : ‖(t:ℂ)*u‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le hu).trans_lt ht1
  simp [x] at ne

theorem arc_unit {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖arc t u‖ = 1 := by
  have nz := denom ht ht1 hu.le
  have r : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq,hu,one_pow]
  have eq : ‖u+(t:ℂ)‖^2 = ‖1+(t:ℂ)*u‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im]
    rw [Complex.normSq_apply] at r
    linear_combination (1-t^2)*r
  have same := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  rw [arc,shape,norm_div,norm_div,same,hu,div_one,div_self (norm_ne_zero_iff.mpr nz)]

theorem adjust_unit (l t : ℝ) {u : ℂ} (hu : ‖u‖ = 1) : ‖adjust l t u‖ = 1 := by
  simp [adjust,Complex.norm_exp,Complex.mul_re,Complex.mul_im,Complex.inv_re,
    Complex.normSq_eq_norm_sq,hu]

theorem reverse_formula (l t : ℝ) (r : ℕ) (c : ℕ → ℂ) (H : ℂ → ℂ)
    (form : ∀ z, H z = Complex.exp (l*z)*∑ i ∈ Finset.range (r+1), c i*z^i)
    {u : ℂ} (hn : u ≠ 0) (hd : 1+(t:ℂ)*u ≠ 0) :
    reverseExp l t r c u = u^r*adjust l t u*H (arc t u) := by
  have e : (l:ℂ)*((1-(t:ℂ)^2)/(1+t*u)+t*u) =
      (l:ℂ)*t*(u-u⁻¹)+l*arc t u := by
    unfold arc shape
    field_simp
    ring
  have q : (∑ i ∈ Finset.range (r+1), c i * u^(r-i) * (shape t u)^i) =
      u^r*(∑ i ∈ Finset.range (r+1), c i*(arc t u)^i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have le : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [pow_sub₀ u hn le,arc,div_pow,div_eq_mul_inv]
    ring
  rw [reverseExp,q,e,Complex.exp_add,adjust,form]
  ring

theorem boundary_slope (G : ℂ → ℂ) (m g : ℝ)
    (hd : HasDerivAt G (g:ℂ) 1) (hm : G 1=m)
    (bound : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖G z‖ ≤ m) : 0 ≤ g := by
  have real : HasDerivAt (fun x : ℝ => (G x).re) g 1 := by
    rw [← Complex.ofReal_one] at hd
    simpa using hd.real_of_complex
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp real).1
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with x hx
  rw [slope_def_field]
  apply div_nonneg_of_nonpos
  · have a := (Complex.re_le_norm (G x)).trans (bound x (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]; exact hx.2.le))
    simpa [hm] using sub_nonpos.mpr a
  · exact sub_nonpos.mpr hx.2.le

theorem disk_bound (l t : ℝ) (r : ℕ) (c : ℕ → ℂ) (H : ℂ → ℂ) (m : ℝ)
    (form : ∀ z, H z = Complex.exp (l*z)*∑ i ∈ Finset.range (r+1), c i*z^i)
    (ht : 0 < t) (ht1 : t < 1) (circle : ∀ z : ℂ, ‖z‖ = 1 → ‖H z‖ ≤ m) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖reverseExp l t r c z‖ ≤ m := by
  have reg : DifferentiableOn ℂ (reverseExp l t r c) (closure (ball (0:ℂ) 1)) := by
    rw [closure_ball 0 one_ne_zero]
    intro u hu
    have d := denom ht ht1 (show ‖u‖ ≤ 1 by simpa using hu)
    apply DifferentiableAt.differentiableWithinAt
    unfold reverseExp shape
    fun_prop (disch := assumption)
  have bd (u : ℂ) (hu : u ∈ frontier (ball (0:ℂ) 1)) : ‖reverseExp l t r c u‖ ≤ m := by
    rw [frontier_ball 0 one_ne_zero] at hu
    have h : ‖u‖ = 1 := by simpa using hu
    have nz : u ≠ 0 := by intro nu; simp [nu] at h
    rw [reverse_formula l t r c H form nz (denom ht ht1 h.le),
      norm_mul,norm_mul,adjust_unit l t h,norm_pow,h,one_pow,one_mul,one_mul]
    exact circle _ (arc_unit ht ht1 h)
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball reg.diffContOnCl bd
  rwa [closure_ball 0 one_ne_zero,mem_closedBall,dist_zero_right]

theorem arc_one {t : ℝ} (ht : 0 < t) : arc t 1 = 1 := by
  have n : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
  simp [arc,shape,div_self n]

theorem d_arc {t : ℝ} (ht : 0 < t) :
    HasDerivAt (arc t) (-(2:ℂ)*t/(1+t)) 1 := by
  have n : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
  have f : HasDerivAt (fun z : ℂ => z) 1 1 := hasDerivAt_id' 1
  have h := ((f.add_const (t:ℂ)).div ((f.const_mul (t:ℂ)).const_add 1)
    (show (1:ℂ)+t*1 ≠ 0 by simpa using n)).div f one_ne_zero
  unfold arc shape
  convert! h using 1
  simp only [ Pi.div_apply,mul_one,one_mul,one_pow,div_one]
  field_simp
  ring

theorem d_adjust (l t : ℝ) : HasDerivAt (adjust l t) (2*l*t) 1 := by
  have f : HasDerivAt (fun z : ℂ => z) 1 1 := hasDerivAt_id' 1
  have h := ((f.sub (f.inv one_ne_zero)).const_mul ((l:ℂ)*t)).cexp
  unfold adjust
  convert! h using 1
  simp
  ring

theorem derivative_bound_open (l t m b : ℝ) (r : ℕ) (c : ℕ → ℂ) (H : ℂ → ℂ)
    (form : ∀ z, H z = Complex.exp (l*z)*∑ i ∈ Finset.range (r+1), c i*z^i)
    (value : H 1=m) (der : HasDerivAt H (b:ℂ) 1)
    (circle : ∀ z : ℂ, ‖z‖ = 1 → ‖H z‖ ≤ m) (ht : 0<t) (ht1 : t<1) :
    2*t*b ≤ (1+t)*(r+2*l*t)*m := by
  have n : (1:ℂ)+t ≠ 0 := by exact_mod_cast (show (1:ℝ)+t ≠ 0 by positivity)
  have eq : reverseExp l t r c =ᶠ[𝓝 1] fun u => u^r*adjust l t u*H (arc t u) := by
    have neq : ∀ᶠ u : ℂ in 𝓝 1, 1+t*u ≠ (0:ℂ) :=
      (show ContinuousAt (fun u : ℂ => 1+t*u) 1 by fun_prop).eventually_ne (by simpa using n)
    filter_upwards [neq,eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with u h hu
    exact reverse_formula l t r c H form hu h
  have v : reverseExp l t r c 1 = (m:ℂ) := by
    rw [eq.eq_of_nhds]
    simp [adjust,arc_one ht,value]
  have ha : HasDerivAt H (b:ℂ) (arc t 1) := by rw [arc_one ht]; exact der
  have hp : HasDerivAt (fun u : ℂ => u^r) (r:ℂ) 1 := by
    simpa using hasDerivAt_pow r (1:ℂ)
  have raw := (hp.mul (d_adjust l t)).mul (ha.comp (1:ℂ) (d_arc ht))
  have der' : HasDerivAt (reverseExp l t r c) (↑(((r:ℝ)+2*l*t)*m-2*t*b/(1+t)):ℂ) 1 := by
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    convert! raw using 1
    simp [adjust,arc_one ht,value]
    ring
  have result := boundary_slope _ _ _ der' v (disk_bound l t r c H m form ht ht1 circle)
  have r' := (div_le_iff₀ (by linarith : 0 < 1+t)).mp (sub_nonneg.mp result)
  linarith only [r']

/-- The parameter t is free, up to and including 1. -/
theorem derivative_bound (l t m b : ℝ) (r : ℕ) (c : ℕ → ℂ) (H : ℂ → ℂ)
    (form : ∀ z, H z = Complex.exp (l*z)*∑ i ∈ Finset.range (r+1), c i*z^i)
    (value : H 1=m) (der : HasDerivAt H (b:ℂ) 1)
    (circle : ∀ z : ℂ, ‖z‖ = 1 → ‖H z‖ ≤ m) (ht : 0<t) (ht1 : t≤1) :
    2*t*b ≤ (1+t)*(r+2*l*t)*m := by
  have continuous : Continuous (fun s : ℝ => (1+s)*(r+2*l*s)*m-2*s*b) := by fun_prop
  apply sub_nonneg.mp
  apply ge_of_tendsto (continuous.continuousWithinAt (x := t) (s := Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s h
  exact sub_nonneg.mpr (derivative_bound_open l s m b r c H form value der circle
    h.1 (h.2.trans_le ht1))

#print axioms MarkedSieve.derivative_bound

#print axioms MarkedSieve.disk_bound
#print axioms MarkedSieve.boundary_slope
end MarkedSieve
