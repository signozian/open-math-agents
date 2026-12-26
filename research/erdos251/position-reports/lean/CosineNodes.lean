import ExtrapolationCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
Decreasing cosine nodes on the half interval. The Lagrange
coefficients at one alternate in sign.
-/
noncomputable section
namespace Report251
open Finset Polynomial
variable {q : ℕ}

def nodes (q : ℕ) (i : Fin (q+1)) : ℝ :=
  (1 + Real.cos ((i.val:ℝ)*Real.pi/q))/4

theorem nodes_half (q : ℕ) (i : Fin (q+1)) :
    nodes q i ∈ Set.Icc (0:ℝ) (1/2) := by
  let t := (i.val:ℝ)*Real.pi/q
  change (1 + Real.cos t)/4 ∈ Set.Icc (0:ℝ) (1/2)
  exact ⟨by linarith [Real.neg_one_le_cos t],by linarith [Real.cos_le_one t]⟩

theorem nodes_anti (hq : 0 < q) : StrictAnti (nodes q) := by
  intro i j h
  have pos : 0 < (q:ℝ) := by exact_mod_cast hq
  have l : (i.val:ℝ) < j.val := by exact_mod_cast h
  have u : (j.val:ℝ) ≤ q := by exact_mod_cast (show j.val ≤ q by omega)
  have a := Real.cos_lt_cos_of_nonneg_of_le_pi
    (x := (i.val:ℝ)*Real.pi/q) (y := (j.val:ℝ)*Real.pi/q) (by positivity)
    ((div_le_iff₀ pos).mpr (by nlinarith [Real.pi_pos]))
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right l Real.pi_pos) pos)
  unfold nodes
  linarith

theorem alternating (v : Fin (q+1) → ℝ) (hv : StrictAnti v)
    (half : ∀ j, v j ∈ Set.Icc (0:ℝ) (1/2)) (i : Fin (q+1)) :
    |coeff v i| = (-1:ℝ)^i.val * coeff v i := by
  let s := univ.erase i
  let a (j : Fin (q+1)) := eval (1:ℝ) (Lagrange.basisDivisor (v i) (v j))
  have h (j : Fin (q+1)) (hj : j ∈ s) :
      |a j| = (if j < i then (-1:ℝ) else 1) * a j := by
    have pos : 0 < 1-v j := by linarith [(half j).2]
    have eq : a j = (v i-v j)⁻¹ * (1-v j) := by simp [a,Lagrange.basisDivisor]
    rw [eq]
    rcases (mem_erase.mp hj).1.lt_or_gt with e|e
    · rw [if_pos e,neg_one_mul,abs_of_neg]
      exact mul_neg_of_neg_of_pos (inv_lt_zero'.mpr (sub_neg.mpr (hv e))) pos
    · rw [if_neg e.not_gt,one_mul,abs_of_pos]
      exact mul_pos (inv_pos.mpr (sub_pos.mpr (hv e))) pos
  have signs : (∏ j ∈ s, if j < i then (-1:ℝ) else 1) = (-1:ℝ)^i.val := by
    have e : s.filter (fun j => j < i) = Iio i := by
      ext j
      simp only [s,mem_filter,mem_erase,mem_univ,and_true,mem_Iio]
      exact and_iff_right_of_imp (fun h => h.ne)
    rw [prod_ite,e,prod_const_one,mul_one,prod_const,Fin.card_Iio]
  have e : coeff v i = ∏ j ∈ s, a j := by
    rw [coeff,Lagrange.basis,eval_prod]
  rw [e,abs_prod,prod_congr rfl h,prod_mul_distrib,signs]

end Report251
#print axioms Report251.nodes_anti
#print axioms Report251.alternating
