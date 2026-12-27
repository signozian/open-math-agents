import ZeroScores

/-!
Regroup the ordered equal-gap pairs. A single left rank has
weight equal to the multiplicity of its terminal gap.
-/
noncomputable section
namespace Carry251
open Remote251 Finset
open Classical

def endGap (Q i : ℕ) := g (i+size Q)
def copies (Q r v : ℕ) := ((row Q r).filter fun j => endGap Q j=v).card

theorem sum_twins (Q r : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ twins Q r, f v.1) =
      ∑ i ∈ row Q r, copies Q r (endGap Q i)*f i := by
  rw [twins,sum_filter,sample,sum_product]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_filter (fun j => equalGap Q (i,j)) (fun _ => f i),sum_const,smul_eq_mul]
  congr 1
  unfold copies endGap
  congr 1
  ext j
  rw [mem_filter,mem_filter]
  simp only [equalGap,eq_comm]

theorem total_copies (Q r : ℕ) :
    (twins Q r).card=∑ i ∈ row Q r, copies Q r (endGap Q i) := by
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_twins Q r (fun _ => 1)

theorem regroup (Q r : ℕ) (D : Finset ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ D, copies Q r v*f v) =
    ∑ i ∈ row Q r, if endGap Q i ∈ D then f (endGap Q i) else 0 := by
  simp only [copies,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem copy_squares (Q r : ℕ) (D : Finset ℕ) :
    (∑ v ∈ D, copies Q r v ^ 2) ≤ (twins Q r).card := by
  simp only [sq]
  rw [regroup Q r D (copies Q r),total_copies]
  exact sum_le_sum (fun i _ => by split_ifs <;> omega)

theorem copy_square (Q r v : ℕ) : copies Q r v ^ 2 ≤ (twins Q r).card := by
  simpa only [sum_singleton] using copy_squares Q r {v}

theorem small_values (Q r H : ℕ) :
    (∑ v ∈ range H, copies Q r v)^2 ≤ H*(twins Q r).card := by
  have v := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℕ)) (copies Q r)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,card_range,mul_one] at v
  exact v.trans (Nat.mul_le_mul_left _ (copy_squares Q r _))

end Carry251
#print axioms Carry251.sum_twins
#print axioms Carry251.total_copies
#print axioms Carry251.regroup
#print axioms Carry251.copy_squares
#print axioms Carry251.copy_square
#print axioms Carry251.small_values
