import FirstExcess

/-!
Three hits give an integral area determinant. A nonzero determinant
uses a definite amount of length. At zero determinant the shorter
step inherits a hit at the original radius.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {a b u v w r : ℝ}

theorem first_part (p : 0 < a) (l : a ≤ b) (g : 0 ≤ r)
    (i : |u| ≤ r) (k : |w| ≤ r) (f : b*(v-u)-a*(w-v)=0) :
    |v-u| ≤ r := by
  have e : (a+b)*(v-u) = a*(w-u) := by linarith only [f]
  have h : 0 < a+b := by linarith only [p,l]
  apply le_of_mul_le_mul_left _ h
  rw [← abs_of_pos h,← abs_mul,e,abs_mul,abs_of_pos h,abs_of_pos p]
  have t := (abs_sub w u).trans (add_le_add k i)
  linarith only [mul_le_mul_of_nonneg_left t p.le,mul_le_mul_of_nonneg_right l g]

theorem determinant_bound (p : 0 < a) (q : 0 < b)
    (i : |u| ≤ r) (j : |v| ≤ r) (k : |w| ≤ r) :
    |b*(v-u)-a*(w-v)| ≤ (a+b)*(2*r) := by
  have c := (abs_sub v u).trans (add_le_add j i)
  have d := (abs_sub w v).trans (add_le_add k j)
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos p,abs_of_pos q]
  linarith only [mul_le_mul_of_nonneg_left c q.le,mul_le_mul_of_nonneg_left d p.le]

theorem short_determinant {i j k : ℕ} {x : ℝ}
    (l : i < j) (t : j < k) {s y z : ℤ}
    (f : (i:ℝ)*x-s=u) (h : (j:ℝ)*x-y=v) (g : (k:ℝ)*x-z=w) :
    ∃ D : ℤ, (↑(k-j:ℕ):ℝ)*(v-u)-(↑(j-i:ℕ):ℝ)*(w-v)=D := by
  refine ⟨(k-j:ℕ)*(s-y)-(j-i:ℕ)*(y-z),?_⟩
  rw [← f,← h,← g]
  push_cast
  rw [Nat.cast_sub l.le,Nat.cast_sub t.le]
  ring

end Return251
#print axioms Return251.first_part
#print axioms Return251.determinant_bound
#print axioms Return251.short_determinant
