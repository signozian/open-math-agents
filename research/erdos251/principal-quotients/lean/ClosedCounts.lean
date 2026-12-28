import ClosedDouble
import EveryArc

/-!
Uniform discrepancy for the two normalizations of the infinite
prime series. The bounds hold on every translated segment with the
chosen length, even for radii zero and one half.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251

set_option exponentiation.threshold 4194304

theorem count_standard {M : ℕ} (p : 0 < M) (h : M ≤ 2^40990) :
    Accurate 11 classicalTotal M := by
  apply Run.accurate (a:=3) Panels.full signed_finish p
  exact h.trans_lt (by decide +kernel)

theorem count_pinned {M : ℕ} (p : 0 < M) (h : M ≤ 2^40989) :
    Accurate 7 total M := by
  apply Run.accurate (a:=7) Doubled.full signed_double p
  exact h.trans_lt (by decide +kernel)

theorem pinned_rotation {M : ℕ} (p : 0 < M) (h : M ≤ 2^40989)
    (start : ℤ) (v r : ℝ) (l : 0 ≤ r) (u : r ≤ 1/2) :
    |(((range M).filter (fun i : ℕ =>
      ∃ z : ℤ, |((start:ℝ)+i)*total-v-z| ≤ r)).card:ℝ)-2*r*M| <
      ((7*(M.log2+1):ℕ):ℝ) :=
  (count_pinned p h).translated start v r l u

end Principal251
#print axioms Principal251.count_standard
#print axioms Principal251.count_pinned
#print axioms Principal251.pinned_rotation
