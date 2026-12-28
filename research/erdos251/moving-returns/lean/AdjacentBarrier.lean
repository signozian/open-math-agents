import Remote

/-!
Two primitive neighbors give a lower bound at every smaller
denominator. The proof also covers fractions outside the interval.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

theorem exterior {a b c d t : ℤ} (m : b*c=a*d+1) (u : 0 < b) (v : 0 < d)
    (r : 0<t) (s : t < b+d) (z : ℤ) :
    (1 ≤ c*t-d*z ∧ b*z-a*t ≤ 0) ∨ (c*t-d*z ≤ 0 ∧ 1 ≤ b*z-a*t) := by
  have h : b*(c*t-d*z)+d*(b*z-a*t)=t := by linear_combination t*m
  by_cases e : 1 ≤ c*t-d*z
  · left
    refine ⟨e,?_⟩
    by_contra! f
    have j := mul_le_mul_of_nonneg_left e u.le
    have k := mul_le_mul_of_nonneg_left (show 1 ≤ b*z-a*t by omega) v.le
    linarith only [s,h,j,k]
  right
  refine ⟨by omega,?_⟩
  by_contra! f
  have j := mul_nonpos_of_nonneg_of_nonpos u.le (show c*t-d*z ≤ 0 by omega)
  have k := mul_nonpos_of_nonneg_of_nonpos v.le (show b*z-a*t ≤ 0 by omega)
  linarith only [h,j,k,r]

theorem barrier {a b c d t : ℕ} (m : b*c=a*d+1) (u : 0 < b) (v : 0 < d)
    (r : 0<t) (s : t < b+d) (z : ℤ) {x w : ℝ} (g : 0 ≤ w)
    (l : w < b*x-a) (k : w < c-d*x) :
    w < |t*x-z| := by
  have y : (b:ℝ)*c=a*d+1 := by exact_mod_cast m
  have e : (t:ℝ)*x-z =
      ((c:ℝ)*t-d*(z:ℝ))*(b*x-a) - (b*(z:ℝ)-(a:ℝ)*t)*(c-d*x) := by
    linear_combination (z-t*x)*y
  have h := exterior (a:=a) (b:=b) (c:=c) (d:=d) (t:=t)
    (by exact_mod_cast m) (by exact_mod_cast u) (by exact_mod_cast v)
    (by exact_mod_cast r) (by exact_mod_cast s) z
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · apply lt_of_lt_of_le _ (le_abs_self _)
    have A := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ (c:ℝ)*t-d*(z:ℝ) by exact_mod_cast p) (g.trans l.le)
    have B := mul_nonpos_of_nonpos_of_nonneg
      (show b*(z:ℝ)-(a:ℝ)*t ≤ 0 by exact_mod_cast q) (g.trans k.le)
    linarith only [l,A,B,e]
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    have A := mul_nonpos_of_nonpos_of_nonneg
      (show (c:ℝ)*t-d*(z:ℝ) ≤ 0 by exact_mod_cast p) (g.trans l.le)
    have B := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ b*(z:ℝ)-(a:ℝ)*t by exact_mod_cast q) (g.trans k.le)
    linarith only [k,A,B,e]

end Parity251
#print axioms Parity251.exterior
#print axioms Parity251.barrier
