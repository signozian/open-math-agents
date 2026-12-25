import Mathlib.Tactic

/-!
The centered product basis and the second moment of a truncated
product on independent Bernoulli bits. A finite orthogonality calculation.
-/
noncomputable section
namespace Joint251
open Finset

def coin (p : ℝ) (y : Bool) := if y then p else 1-p
def bit (p t : ℝ) (y : Bool) := t * ((if y then 1 else 0)-p)
def variance (p t : ℝ) := t^2*p*(1-p)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basisBit (p t : ℝ) (S : Finset ι) (x : ι → Bool) := ∏ i ∈ S, bit p t (x i)
def probability (p : ℝ) (x : ι → Bool) := ∏ i, coin p (x i)

theorem orthogonal (p t : ℝ) (S T : Finset ι) :
    (∑ x : ι → Bool, probability p x * (basisBit p t S x * basisBit p t T x)) =
      if S = T then variance p t ^ S.card else 0 := by
  let b (U : Finset ι) (i : ι) (y : Bool) := if i ∈ U then bit p t y else 1
  have id (U : Finset ι) (x : ι → Bool) : basisBit p t U x = ∏ i, b U i (x i) := by
    simp only [basisBit,b,prod_ite_mem,univ_inter]
  let f (i : ι) (y : Bool) := coin p y * (b S i y * b T i y)
  have split : (∑ x : ι → Bool, probability p x * (basisBit p t S x * basisBit p t T x)) =
      ∏ i, ∑ y, f i y := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [id,id]
    simp only [f,probability,prod_mul_distrib]
  rw [split]
  by_cases eq : S = T
  · rw [if_pos eq]
    have val (i : ι) : (∑ y, f i y) = if i ∈ S then variance p t else 1 := by
      by_cases hi : i ∈ S <;> simp [f,b,← eq,hi,coin,bit,variance]
      ring
    simp only [val,prod_ite_mem,univ_inter,prod_const]
  · rw [if_neg eq]
    by_cases sub : S ⊆ T
    · obtain ⟨i,ht,hs⟩ := not_subset.mp (show ¬ T ⊆ S from fun h => eq (Subset.antisymm sub h))
      apply prod_eq_zero (mem_univ i)
      simp [f,b,ht,hs,coin,bit]
      ring
    · obtain ⟨i,hs,ht⟩ := not_subset.mp sub
      apply prod_eq_zero (mem_univ i)
      simp [f,b,ht,hs,coin,bit]
      ring

def chaos (p t : ℝ) (c : Finset ι → ℝ) (x : ι → Bool) :=
  ∑ S : Finset ι, c S * basisBit p t S x

theorem square_mean (p t : ℝ) (c : Finset ι → ℝ) :
    (∑ x : ι → Bool, probability p x * chaos p t c x ^ 2) =
      ∑ S : Finset ι, c S ^ 2 * variance p t ^ S.card := by
  have eq (x : ι → Bool) : probability p x * chaos p t c x ^ 2 =
      ∑ S : Finset ι, ∑ T : Finset ι,
        (c S * c T) * (probability p x * (basisBit p t S x * basisBit p t T x)) := by
    rw [sq,chaos,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonal]
  simp [mul_ite,sq]

end Joint251
#print axioms Joint251.orthogonal
#print axioms Joint251.square_mean
