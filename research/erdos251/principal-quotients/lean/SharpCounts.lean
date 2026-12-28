import ExcessArc
import ClosedCounts

/-!
No external data hypotheses are needed for integer sharpness.
Both lower witnesses have length less than two to the 28,326.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

set_option exponentiation.threshold 4194304

theorem lower_standard :
    ∃ M : ℕ, 0 < M ∧ M < 2^28326 ∧ Excess 10 classicalTotal M := by
  have a : Regular Panels.seed := start_regular 3
  have h := Panels.late.back (Panels.early.regular a) signed_finish
  exact Run.excess (a:=3) Panels.early h (by decide +kernel) (by decide +kernel)

theorem lower_pinned :
    ∃ M : ℕ, 0 < M ∧ M < 2^28325 ∧ Excess 6 total M := by
  have a : Regular Doubled.seed := start_regular 7
  have h := Doubled.late.back (Doubled.early.regular a) signed_double
  exact Run.excess (a:=7) Doubled.early h (by decide +kernel) (by decide +kernel)

theorem Separated.not_fraction {C b : ℕ} {x : ℝ} (p : Separated C x b)
    (z : ℤ) : (b:ℝ)*x ≠ z := by
  intro e
  have f := p z
  rw [e,sub_self,abs_zero,mul_zero] at f
  norm_num at f

theorem denominator_standard (r : ℚ) (h : classicalTotal = r) : 2^40990 < r.den := by
  by_contra! t
  apply (closed_price r.den_pos t).not_fraction r.num
  rw [h,Rat.cast_def]
  field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast r.den_nz]

theorem denominator_pinned (r : ℚ) (h : total = r) : 2^40989 < r.den := by
  by_contra! t
  apply (closed_double r.den_pos t).not_fraction r.num
  rw [h,Rat.cast_def]
  field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast r.den_nz]

end Principal251
#print axioms Principal251.lower_standard
#print axioms Principal251.lower_pinned
#print axioms Principal251.Separated.not_fraction
#print axioms Principal251.denominator_standard
#print axioms Principal251.denominator_pinned
