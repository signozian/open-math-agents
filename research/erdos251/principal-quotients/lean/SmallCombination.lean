import ReadPrime

/-!
An elementary best approximation inequality in arbitrary integer
coordinates. The denominator of a short vector forces the signs of
its coordinates, so the two approximation errors reinforce each other.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

theorem coefficient_size {r : ℤ} (h : r ≠ 0) (x : ℝ) :
    x^2 ≤ ((r:ℝ)*x)^2 := by
  rw [sq_le_sq, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg x) (by exact_mod_cast Int.one_le_abs h)

theorem additive_size {x y : ℝ} (h : 0 ≤ x*y) : x^2 ≤ (x+y)^2 := by
  nlinarith only [h,sq_nonneg y]

theorem combination {r s : ℤ} {u v x y : ℝ}
    (l : 0 ≤ u) (k : 0 < v) (e : x*y ≤ 0)
    (p : 0 < |r*u+s*v|) (t : |r*u+s*v| < v) :
    |x| ≤ |r*x+s*y| := by
  have f (h : s ≠ 0) : (r:ℝ)*s < 0 := by
    by_contra! no
    have b : 0 ≤ (s*v)*(r*u) := by
      rw [show (s*v)*(r*u) = (r:ℝ)*s*(u*v) by ring]
      exact mul_nonneg no (mul_nonneg l k.le)
    have a := (coefficient_size h v).trans (additive_size b)
    rw [sq_le_sq,abs_of_pos k,add_comm] at a
    exact t.not_ge a
  have b : (r:ℝ)*s ≤ 0 := by
    by_cases h : s=0
    · simp [h]
    exact (f h).le
  have c : r ≠ 0 := by
    intro a
    by_cases h : s=0
    · simp [a,h] at p
    simpa [a] using f h
  rw [← sq_le_sq]
  apply (coefficient_size c x).trans
  apply additive_size
  rw [show (r*x)*(s*y) = (r:ℝ)*s*(x*y) by ring]
  exact mul_nonneg_of_nonpos_of_nonpos b e

end Principal251
#print axioms Principal251.coefficient_size
#print axioms Principal251.additive_size
#print axioms Principal251.combination
