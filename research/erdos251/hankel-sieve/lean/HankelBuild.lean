import HankelRoots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Construct the quotient from the tail equations. Verify the coefficient
identities, the absence of poles, and the derivative at zero.
-/
noncomputable section
namespace Hankel251
open Finset
open scoped ComplexConjugate

def coefP (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - v 0
  | j+1 => v j - v (j+1)

def embed (b : ℕ → ℝ) (i : ℕ) : ℂ := b i

def poly (d : ℕ) (v : ℕ → ℝ) (z : ℂ) :=
  1+(z-1)*∑ i ∈ range d, (v i:ℂ)*z^i

def wave (d : ℕ) (v : ℕ → ℝ) (δ : ℝ) (z : ℂ) :=
  poly d v (Complex.exp (δ*z)) / poly d v (Complex.exp (-(δ*z)))

theorem poly_value (d : ℕ) (v : ℕ → ℝ) (vd : v d = 0) (z : ℂ) :
    value d (embed (coefP v)) z = poly d v z := by
  let f (i : ℕ) := (v i:ℂ)*z^i
  have one (i : ℕ) : embed (coefP v) (i+1) * z^(i+1) =
      (z-1)*f i - (f (i+1)-f i) := by
    unfold f embed
    rw [coefP,pow_succ]
    push_cast
    ring
  rw [value,sum_range_succ']
  simp only [one,sum_sub_distrib,← mul_sum]
  have e := Finset.sum_range_sub f d
  rw [sum_sub_distrib] at e
  rw [e]
  have fd : f d = 0 := by simp [f,vd]
  rw [fd,poly]
  unfold f embed
  rw [coefP]
  push_cast
  ring

theorem solve_step (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (vd : v d = 0) (solve : ∀ i < d, v i + applyH d b v i = tailH d b i) :
    ∀ i ≤ d, v i + applyH d b v i = tailH d b i := by
  intro i hi
  rcases hi.eq_or_lt with h | h
  · subst i
    have zer (j : ℕ) : b (d+j) = 0 := out _ (by omega)
    simp [applyH,tailH,vd,zer]
  · exact solve i h

theorem coeff_eq (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (vd : v d = 0) (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (i : ℕ) (hi : i < d) :
    coefP v (i+1) = applyH d b (coefP v) i := by
  have relation : applyH d b (coefP v) i = b i + applyH d b v (i+1) - applyH d b v i := by
    let f (j : ℕ) := b (i+j)*v j
    have e (j : ℕ) : b (i+(j+1))*coefP v (j+1) =
        b (i+1+j)*v j - f (j+1) := by
      unfold f
      rw [coefP,show i+(j+1)=i+1+j by omega]
      ring
    have eq := Finset.sum_range_succ' (fun j => b (i+j)*coefP v j) d
    rw [sum_range_succ,out (i+d) (by omega),zero_mul,add_zero] at eq
    simp only [e,sum_sub_distrib] at eq
    have tel := Finset.sum_range_sub f d
    rw [sum_sub_distrib,show f d = 0 by simp [f,vd],show f 0=b i*v 0 by simp [f]] at tel
    rw [applyH,eq]
    rw [show (∑ j ∈ range d, f (j+1)) = (0 - b i*v 0) + ∑ j ∈ range d, f j by linarith]
    simp only [Nat.add_zero,coefP,applyH,f]
    ring
  rw [coefP,relation]
  linarith only [solve i hi,solve_step d b v out vd solve (i+1) hi,tail_step d b out i]

theorem disk (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (vd : v d = 0) (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (small : Strict d (embed b)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    poly d v z ≠ 0 := by
  rw [← poly_value d v vd]
  refine zero_free d (embed b) (embed (coefP v)) ?_ small ?_ ?_ hz
  · exact fun i hi => by simp [embed, out i hi]
  · intro i hi
    have eq := congrArg Complex.ofReal (coeff_eq d b v out vd solve i hi)
    simpa [action,embed,applyH] using eq
  · rw [poly_value d v vd]
    simp [poly]

theorem no_pole (d : ℕ) (b v : ℕ → ℝ) (out : ∀ i ≥ d, b i = 0)
    (vd : v d = 0) (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (small : Strict d (embed b)) (δ : ℝ) (hd : 0 ≤ δ)
    {z : ℂ} (hz : 0 ≤ z.re) : poly d v (Complex.exp (-(δ*z))) ≠ 0 := by
  apply disk d b v out vd solve small
  rw [Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hd hz)

theorem composite_deriv (d : ℕ) (v : ℕ → ℝ) (δ : ℝ) :
    HasDerivAt (fun z : ℂ => poly d v (Complex.exp (δ*z)))
      ((δ:ℂ) * ↑(∑ i ∈ range d, v i)) 0 := by
  have e := ((hasDerivAt_id' (0:ℂ)).const_mul (δ:ℂ)).cexp
  let tail (z : ℂ) := ∑ i ∈ range d, (v i:ℂ)*(Complex.exp (δ*z))^i
  have h : DifferentiableAt ℂ tail 0 := by unfold tail; fun_prop
  simpa [poly,tail,Complex.ofReal_sum] using
    (((e.sub_const 1).fun_mul h.hasDerivAt).const_add 1)

theorem wave_deriv (d : ℕ) (v : ℕ → ℝ) (δ : ℝ) :
    HasDerivAt (wave d v δ) (↑(2*δ*(∑ i ∈ range d, v i))) 0 := by
  have pos := composite_deriv d v δ
  have neg := composite_deriv d v (-δ)
  simp only [Complex.ofReal_neg,neg_mul] at neg
  have ne : poly d v (Complex.exp (-((δ:ℂ)*0))) ≠ 0 := by simp [poly]
  have h := pos.fun_div neg ne
  simp only [mul_zero,neg_zero,Complex.exp_zero,show poly d v 1=1 by simp [poly],
    mul_one,one_mul,one_pow,div_one] at h
  rw [show (↑(2*δ*(∑ i ∈ range d, v i)):ℂ) =
      (δ:ℂ)*↑(∑ i ∈ range d, v i)- -((δ:ℂ)*↑(∑ i ∈ range d, v i)) by
        push_cast
        ring]
  exact h

end Hankel251

#print axioms Hankel251.poly_value
#print axioms Hankel251.coeff_eq
#print axioms Hankel251.disk
#print axioms Hankel251.no_pole
#print axioms Hankel251.wave_deriv
