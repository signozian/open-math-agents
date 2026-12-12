import HalfPlane

/-!
Product tests on finite spaces. A one-column growth estimate for each
factor in a separated expansion is enough. The coefficients in the
expansion can have either sign.
-/
noncomputable section
namespace Divisor251
open Finset

variable {ι Ω R : Type*} [Fintype ι] [Fintype Ω] [Fintype R] [DecidableEq ι]

def transform (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ) (s : ℂ) :=
  ∑ x, (w x : ℂ) * ∏ i, H i (x i) s

def localSum (v : Ω → ℝ) (A : Ω → ℂ → ℂ) (s : ℂ) := ∑ x, (v x : ℂ)*A x s

theorem factored (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i)) (s : ℂ) :
    transform w H s = ∑ r, (c r : ℂ) * ∏ i, localSum (v r i) (H i) s := by
  simp only [transform,hw,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := Fintype.prod_sum (κ := fun _ : ι => Ω)
    (fun i y => (v r i y : ℂ)*H i y s)
  simp only [localSum]
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib,mul_assoc]

theorem transform_growth (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {b : ℝ} (hb : 0 ≤ b) (total : ∀ r, ∑ i, cost r i ≤ b)
    (parts : ∀ r i, Growth (localSum (v r i) (H i)) (cost r i)) :
    Growth (transform w H) b := by
  have eq := funext (factored w H c v hw)
  rw [eq]
  refine Growth.sum univ (fun r s => (c r : ℂ) * ∏ i, localSum (v r i) (H i) s) hb ?_
  intro r _
  refine Growth.scale _ (Growth.mono ?_ (total r))
  exact Growth.prod univ (fun i => localSum (v r i) (H i)) (cost r)
    (fun i _ => parts r i)

theorem product_deriv {α : Type*} (S : Finset α) (F : α → ℂ → ℂ) (d : α → ℝ)
    (init : ∀ i, F i 0 = 1) (hd : ∀ i, HasDerivAt (F i) (d i : ℂ) 0) :
    HasDerivAt (fun z => ∏ i ∈ S, F i z) (↑(∑ i ∈ S, d i)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,Finset.sum_insert ha]
    simpa [init] using (hd a).fun_mul ih

theorem transform_deriv (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ) (d : ι → Ω → ℝ)
    (init : ∀ i y, H i y 0 = 1)
    (hd : ∀ i y, HasDerivAt (H i y) (d i y : ℂ) 0) :
    HasDerivAt (transform w H) (↑(∑ x, w x * ∑ i, d i (x i))) 0 := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  refine HasDerivAt.fun_sum ?_
  intro x _
  simpa only [Complex.ofReal_sum] using
    (product_deriv univ (fun i => H i (x i)) (fun i => d i (x i))
      (fun i => init i _) (fun i => hd i _)).const_mul (w x : ℂ)

theorem transform_norm (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (bound : ∀ i y t, ‖H i y ((t : ℝ) * Complex.I)‖ ≤ 1) (t : ℝ) :
    ‖transform w H (t * Complex.I)‖ ≤ ∑ x, |w x| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => bound i _ _)

theorem column_bound (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ) (d : ι → Ω → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {b : ℝ} (hb : 0 ≤ b) (total : ∀ r, ∑ i, cost r i ≤ b)
    (parts : ∀ r i, Growth (localSum (v r i) (H i)) (cost r i))
    (nonneg : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (init : ∀ i y, H i y 0 = 1) (hd : ∀ i y, HasDerivAt (H i y) (d i y : ℂ) 0)
    (bound : ∀ i y t, ‖H i y ((t : ℝ) * Complex.I)‖ ≤ 1) :
    ∑ x, w x * ∑ i, d i (x i) ≤ b := by
  have h := transform_growth w H c v cost hw hb total parts
  refine h.slope ?_ ?_ (transform_deriv w H d init hd)
  · simpa [transform,init,← Complex.ofReal_sum] using congrArg Complex.ofReal mass
  · intro y
    refine (transform_norm w H bound y).trans ?_
    simpa [abs_of_nonneg (nonneg _)] using mass.le

end Divisor251

#print axioms Divisor251.factored
#print axioms Divisor251.transform_growth
#print axioms Divisor251.transform_deriv
#print axioms Divisor251.transform_norm
#print axioms Divisor251.column_bound
