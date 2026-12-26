import ModeLoss
import MaskInterpolation

/-!
The cost of passing to the interpolation nodes is the sum of the
absolute Lagrange weights, independently of the product dimension.
-/
noncomputable section
namespace Report251
open Finset
variable {ι J Γ : Type*} [Fintype J] [DecidableEq J] [Fintype Γ] [Fintype ι]
    [DecidableEq ι]

def price (v : J → ℝ) := ∑ j, |coeff v j|

theorem mask_price (v : J → ℝ) (half : ∀ j, v j ∈ Set.Icc (0:ℝ) (1/2)) :
    (interpolateMasks ι v).weight = price v := by
  rw [Scheme.weight,Fintype.sum_prod_type,price]
  apply sum_congr rfl
  intro i _
  simp only [interpolateMasks,abs_mul,abs_of_nonneg (prob_nonneg (half i) _),
    ← mul_sum,prob_mass,mul_one]

theorem mask_loss (v : J → ℝ) (half : ∀ j, v j ∈ Set.Icc (0:ℝ) (1/2))
    (c : Γ → ℂ) (d : Γ → ι → ℝ)
    (hd : ∀ u i, d u i ∈ Set.Icc (0:ℝ) 1) :
    (interpolateMasks ι v).loss (expense c d) ≤
      price v ^ 2 * penalty c d := by
  let F (i j : J) (A B : Mask ι) := |coeff v i| * |coeff v j| *
    (prob (v i) A * prob (v j) B * expense c d (both A B))
  have eq : (interpolateMasks ι v).loss (expense c d) =
      ∑ i, ∑ j, ∑ A, ∑ B, F i j A B := by
    rw [Scheme.loss,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset (Mask ι)))]
    apply sum_congr rfl
    intro A _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro B _
    simp only [interpolateMasks,F,abs_mul,abs_of_nonneg (prob_nonneg (half i) A),
      abs_of_nonneg (prob_nonneg (half j) B)]
    ring
  rw [eq,price,sq,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  have h := mul_le_mul_of_nonneg_left (expense_bound c d hd (v i) (v j)
    (half i) (half j)) (by positivity : 0 ≤ |coeff v i| * |coeff v j|)
  simpa only [mul_sum,mul_assoc,F] using h

end Report251
#print axioms Report251.mask_price
#print axioms Report251.mask_loss
