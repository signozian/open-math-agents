import WeightCriterion

/-!
The two cubic comparisons used for the square-decay potential.
They apply uniformly even when a single gap is a tiny fraction
of the remaining height.
-/
noncomputable section
namespace Limit251

variable {x r : ℝ}

theorem lower_sign (p : 0 < r) (q : r < 1) (a : 1 ≤ x) :
    r^2*(x+2)^3 ≤ (x+2*r)^3 := by
  have x2 : 1 ≤ x^2 := one_le_pow₀ a
  have x3 : 1 ≤ x^3 := one_le_pow₀ a
  have b : 0 ≤ (1+r)*x^3 + 6*r*x^2 - 8*r^2 := by
    linarith only [mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 1+r),
      mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ 6*r),
      mul_nonneg (sub_nonneg.mpr q.le) (by positivity : 0 ≤ 1+8*r)]
  linarith only [mul_nonneg (sub_nonneg.mpr q.le) b]

theorem upper_sign (p : 0 < r) (q : r < 1) (a : 1 ≤ x) :
    r^2*(1-2*r)*(x+2)^3 ≤ (3-4*r)*(x+2*r)^3 := by
  have t : 0 < 1-r := sub_pos.mpr q
  have u : 0 < 3-2*r := by linarith only [q]
  have v : 0 < 3*x+4*r-1 := by linarith only [p,a]
  have l : 0 < x := by linarith only [a]
  have b : 0 ≤ (1-r)*(3+2*r)*x^3+6*r*(3-2*r)*x^2+8*r^2*(3*x+4*r-1) := by
    positivity
  linarith only [mul_nonneg t.le b]

def leftSide (r x : ℝ) := 9/(x+2)^2 - 9*r^2/(x+2*r)^2
def rightSide (r x : ℝ) :=
  (x+(4*r-1))^2 / (4*r^2) * (1/(x+2)^2 - r^2/(x+2*r)^2)

def boost (r : ℝ) := leftSide r (1+2*r)

theorem boost_gain (p : 0 < r) (q : r < 1) :
    (1+r/4)*((1-r)/(1+2*r)) ≤ boost r := by
  have c : 0 ≤ 51 + 164*r + 156*r^2 - 192*r^3 - 64*r^4 := by
    have m := sub_nonneg.mpr q.le
    linarith only [mul_nonneg m (by positivity : 0 ≤ 64*r^3 + 256*r^2 + 100*r),
      show 0 ≤ 51+64*r by positivity]
  unfold boost leftSide
  field_simp
  linarith only [mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr q.le)) c]

theorem boost_pos (p : 0 < r) (q : r < 1) : 0 < boost r :=
  lt_of_lt_of_le (mul_pos (by positivity) (div_pos (sub_pos.mpr q) (by positivity)))
    (boost_gain p q)

end Limit251
#print axioms Limit251.lower_sign
#print axioms Limit251.upper_sign
#print axioms Limit251.boost_gain
