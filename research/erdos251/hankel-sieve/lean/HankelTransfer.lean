import BandAccount
import Columns

/-!
A finite column inequality for nonnegative weights. The local growth
hypotheses and the compensated derivative bounds are stated explicitly.
The application to competing labels uses the signed estimate in the
companion study on divisor weights.
-/
noncomputable section
namespace Hankel251
open Finset Divisor251

structure Test (d : ℕ) (δ : ℝ) where
  b : ℕ → ℝ
  v : ℕ → ℝ
  outside : ∀ i ≥ d, b i = 0
  stop : v d = 0
  solve : ∀ i < d, v i + applyH d b v i = tailH d b i
  contract : Strict d (embed b)

variable {ι Ω R : Type*} [Fintype ι] [Fintype Ω] [Fintype R] [DecidableEq ι]

theorem unhit_bound (d : ℕ) (δ : ℝ) (hd : 0 ≤ δ)
    (test : ι → Ω → Test d δ) (hitFree : ι → Ω → ℝ)
    (w : (ι → Ω) → ℝ) (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {B : ℝ} (hb : 0 ≤ B) (total : ∀ r, ∑ i, cost r i ≤ B)
    (parts : ∀ r i, Growth (localSum (v r i) (fun y => wave d (test i y).v δ)) (cost r i))
    (nonneg : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (u E : ℝ)
    (lower : ∀ i y, 2*u*hitFree i y - E ≤ 2*δ*(∑ j ∈ range d, (test i y).v j)) :
    2*u*(∑ x, w x * ∑ i, hitFree i (x i)) ≤ B + Fintype.card ι * E := by
  let H (i : ι) (y : Ω) := wave d (test i y).v δ
  let slope (i : ι) (y : Ω) := 2*δ*(∑ j ∈ range d, (test i y).v j)
  have bd := column_bound w H c v cost slope hw hb total parts nonneg mass
    (fun i y => wave_zero d _ _) (fun i y => wave_deriv d _ _)
    (fun i y t => (wave_boundary d _ _ (test i y).outside (test i y).stop
      (test i y).solve (test i y).contract δ hd t).le)
  have row (x : ι → Ω) : 2*u*(w x * ∑ i, hitFree i (x i)) - w x*(Fintype.card ι*E) ≤
      w x * ∑ i, slope i (x i) := by
    have le := sum_le_sum (s := univ) (fun i _ => lower i (x i))
    rw [sum_sub_distrib,← mul_sum, sum_const,card_univ,nsmul_eq_mul] at le
    rw [mul_left_comm,← mul_sub]
    exact mul_le_mul_of_nonneg_left le (nonneg x)
  have upper := (sum_le_sum (s := univ) fun x _ => row x).trans bd
  rw [sum_sub_distrib,← mul_sum,← sum_mul,mass,one_mul] at upper
  linarith only [upper]

end Hankel251
#print axioms Hankel251.unhit_bound
