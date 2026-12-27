import ExceptionalMultiples

/-!
A mask with a small denominator in the indicated multiplier range
gives a rational approximation of the unedited value. Approximations
at nearby input lengths must agree after clearing one power of two.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

structure ClosePoint (x : ℝ) (t b : ℕ) (y : ℝ) : Prop where
  pos : 0 < b
  small : b ≤ 2^(57*t)
  rat : clears (2^(251*t)*b) y
  err : (2:ℝ)^(441*t) * b * |x-y| ≤ 1

variable {x y z : ℝ} {t u b c : ℕ}

theorem ClosePoint.quarter (a : ClosePoint x t b y) (p : 0 < t)
    (v : 5*u ≤ 7*t) (s : c ≤ 2^(57*u)) :
    (2:ℝ)^(251*u)*b*c*|x-y| ≤ 1/4 := by
  have d : (c:ℝ) ≤ 2^(57*u) := by exact_mod_cast s
  have e : (2:ℝ)^(251*u)*c*4 ≤ 2^(441*t) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left d (by positivity)) (by norm_num : (0:ℝ) ≤ 4))
    rw [show (4:ℝ)=2^2 by norm_num,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := mul_le_mul_of_nonneg_right e
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (abs_nonneg (x-y)))
  linarith only [h,a.err]

theorem ClosePoint.later (a : ClosePoint x t b y) (p : 0 < t)
    (l : t ≤ u) (v : 5*u ≤ 7*t) (d : ClosePoint x u c z) : y=z := by
  have h := a.quarter p v d.small
  have f := d.quarter (by omega : 0 < u) (u:=u) (by omega)
    (a.small.trans (Nat.pow_le_pow_right (by decide) (by omega)) : b ≤ 2^(57*u))
  have r : clears (2^(251*u)*b*c) y := by
    exact a.rat.scale ((mul_dvd_mul_right (pow_dvd_pow 2 (by omega : 251*t ≤ 251*u)) b).trans
      (dvd_mul_right _ _))
  have s : clears (2^(251*u)*b*c) z := by
    rw [mul_right_comm]
    exact d.rat.scale (dvd_mul_right _ _)
  have w := Nat.mul_pos (Nat.mul_pos (by positivity : 0<2^(251*u)) a.pos) d.pos
  apply cleared_equal r s w
  push_cast
  have e := abs_sub_le y x z
  rw [abs_sub_comm y x] at e
  have k := mul_le_mul_of_nonneg_left e (by positivity :
    (0:ℝ) ≤ (2:ℝ)^(251*u)*b*c)
  linarith only [k,h,f]

theorem ClosePoint.agree (a : ClosePoint x t b y) (d : ClosePoint x u c z)
    (p : 0 < t) (v : 5*u ≤ 7*t) (r : 5*t ≤ 7*u) : y=z := by
  rcases le_total t u with l|l
  · exact a.later p l v d
  exact (d.later (by omega) l r a).symm

end Interval251
#print axioms Interval251.ClosePoint.quarter
#print axioms Interval251.ClosePoint.later
#print axioms Interval251.ClosePoint.agree
