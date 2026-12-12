import HankelDisk

/-!
The derivative calculation for a real Hankel matrix, with indices
starting at zero. The first coefficient in the paper is b 0 here.
-/
noncomputable section
namespace Hankel251
open Finset

def applyH (d : ℕ) (b v : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range d, b (i+j)*v j
def tailH (d : ℕ) (b : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range d, b (i+j)

theorem tail_step (d : ℕ) (b : ℕ → ℝ) (outside : ∀ i ≥ d, b i = 0) (i : ℕ) :
    tailH d b i - tailH d b (i+1) = b i := by
  have e := telescope d (fun j => b (i+j))
  simp only [← Nat.add_assoc, Nat.add_zero, outside (i+d) (by omega), sum_sub_distrib] at e
  have h : tailH d b (i+1) = ∑ j ∈ range d, b (i+j+1) := by
    apply sum_congr rfl
    intro j _
    rw [show i+1+j=i+j+1 by omega]
  rw [h,tailH]
  linarith

theorem first_moment (d : ℕ) (b : ℕ → ℝ) (outside : ∀ i ≥ d, b i = 0) :
    ∑ i ∈ range d, tailH d b i = ∑ i ∈ range d, ((i:ℝ)+1)*b i := by
  have zero : tailH d b d = 0 := sum_eq_zero fun j _ => outside _ (by omega)
  let f (i : ℕ) := (i:ℝ)*tailH d b i
  have step (i : ℕ) : tailH d b i - ((i:ℝ)+1)*b i = f (i+1)-f i := by
    unfold f
    push_cast
    linear_combination ((i:ℝ)+1)*(tail_step d b outside i)
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp only [step,telescope]
  simp [f,zero]

theorem column_sum (d : ℕ) (b v : ℕ → ℝ) :
    ∑ i ∈ range d, applyH d b v i = ∑ j ∈ range d, tailH d b j * v j := by
  unfold applyH tailH
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm i j]

theorem slope_identity (d : ℕ) (b v : ℕ → ℝ) (outside : ∀ i ≥ d, b i = 0)
    (solve : ∀ i < d, v i + applyH d b v i = tailH d b i) :
    ∑ i ∈ range d, v i = (∑ i ∈ range d, ((i:ℝ)+1)*b i) -
      ∑ i ∈ range d, tailH d b i * v i := by
  have h := Finset.sum_congr (s₁ := range d) rfl fun i hi => solve i (mem_range.mp hi)
  rw [sum_add_distrib, column_sum, first_moment d b outside] at h
  exact eq_sub_of_add_eq h

theorem expense (d : ℕ) (B v : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (coercive : c * (∑ i ∈ range d, v i ^ 2) ≤ ∑ i ∈ range d, B i * v i) :
    (∑ i ∈ range d, B i * v i) ≤ (∑ i ∈ range d, B i^2)/c := by
  have h : 0 ≤ ∑ i ∈ range d, (B i ^ 2 - 2*c*(B i*v i) + c^2*v i^2) := by
    apply sum_nonneg
    intro i _
    nlinarith [sq_nonneg (B i-c*v i)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at h
  rw [le_div_iff₀ hc]
  linarith only [h, mul_le_mul_of_nonneg_left coercive hc.le]

theorem slope_lower (d : ℕ) (b v : ℕ → ℝ) (outside : ∀ i ≥ d, b i = 0)
    (solve : ∀ i < d, v i + applyH d b v i = tailH d b i)
    (r : ℝ) (hr : r < 1)
    (small : -(r * ∑ i ∈ range d, v i^2) ≤ ∑ i ∈ range d, applyH d b v i * v i) :
    (∑ i ∈ range d, ((i:ℝ)+1)*b i) - (∑ i ∈ range d, tailH d b i^2)/(1-r) ≤
      ∑ i ∈ range d, v i := by
  rw [slope_identity d b v outside solve]
  apply sub_le_sub_left
  apply expense d (tailH d b) v (1-r) (by linarith)
  have f : ∑ i ∈ range d, tailH d b i * v i =
      (∑ i ∈ range d, v i^2) + ∑ i ∈ range d, applyH d b v i * v i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← solve i (mem_range.mp hi)]
    ring
  linarith only [small,f]

end Hankel251
#print axioms Hankel251.tail_step
#print axioms Hankel251.first_moment
#print axioms Hankel251.column_sum
#print axioms Hankel251.slope_identity
#print axioms Hankel251.expense
#print axioms Hankel251.slope_lower
