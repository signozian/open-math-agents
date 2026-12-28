import ReturnSigns
import EndSigns

/-!
The maximum and both equality cases can be checked throughout an
uncertain real interval using just three integer comparisons.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {W H Q B : ℕ} {u v : Col} {x : ℝ}

theorem Box.maximum (g : Box x W H Q) (d : 4 ≤ B)
    (p : 0 < v.2) (h : Unity u v)
    (a : 2*Q+B*u.2*(W+H) < B*Q*u.1)
    (b : Q+3*B*Q*v.1 < 3*B*v.2*W)
    (c : 2*B*v.2*(W+H) ≤ Q+2*B*Q*v.1) :
    SharpZero x (1/B) v.2 := by
  have y : (4:ℝ) ≤ B := by exact_mod_cast d
  have f : 0 < (B:ℝ) := by linarith only [y]
  have m := Nat.cast_pos (α:=ℝ) |>.mpr g.1
  have k : (B:ℝ)*Q*(1/B) = Q := by field_simp
  have z : (0:ℝ) ≤ (B:ℝ)*Q := by positivity
  refine maximum_from_signs p h (by positivity) (one_div_le_one_div_of_le (by norm_num) y) ?_ ?_ ?_
  · have r : 2*(Q:ℝ)+(B:ℝ)*u.2*(W+H)<(B:ℝ)*Q*u.1 := by exact_mod_cast a
    have t := mul_le_mul_of_nonneg_left g.2.2 (by positivity : (0:ℝ)≤(B:ℝ)*u.2)
    apply lt_of_mul_lt_mul_left _ z
    unfold err
    linarith only [k,r,t]
  · have r : (Q:ℝ)+3*(B:ℝ)*Q*v.1<3*(B:ℝ)*v.2*W := by exact_mod_cast b
    have t := mul_le_mul_of_nonneg_left g.2.1 (by positivity : (0:ℝ)≤(B:ℝ)*v.2)
    apply lt_of_mul_lt_mul_left _ z
    unfold err
    linarith only [k,r,t]
  have r : 2*(B:ℝ)*v.2*(W+H) ≤ (Q:ℝ)+2*(B:ℝ)*Q*v.1 := by exact_mod_cast c
  have t := mul_le_mul_of_nonneg_left g.2.2 (by positivity : (0:ℝ)≤(B:ℝ)*v.2)
  apply le_of_mul_le_mul_left _ (mul_pos f m)
  unfold err
  linarith only [k,r,t]

end Principal251
#print axioms Principal251.Box.maximum
