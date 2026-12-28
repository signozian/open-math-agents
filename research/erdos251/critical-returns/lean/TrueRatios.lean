import OpenLimit

/-!
The two exact scaled floors refer to ratios of suprema over every
positive length. Their integer constants can be regenerated from
the prime sieve in the preceding study.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

def ratio (x r : ℝ) := bestClosed x r / bestOpen x r

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem jump_positive : 0 < jumpTime := lt_of_lt_of_le (by positivity) jump_bits.1

theorem prime_digits :
    ⌊(↑(10^3800:ℕ):ℝ)*ratio classicalTotal jumpRadius⌋₊ = firstFloor := by
  rw [ratio,standard_jump.identity jump_positive]
  exact first_digits

theorem pinned_digits :
    ⌊(↑(10^3800:ℕ):ℝ)*ratio total (2*jumpRadius)⌋₊ = secondFloor := by
  rw [ratio,pinned_jump.identity jump_positive,← jump_double.1]
  have e : deficit total Doubled.pivot.1=2*jumpRadius := by
    rw [deficit,jump_double.1,jump_double.2,jumpRadius,deficit,classicalTotal_eq,jumpTime]
    push_cast
    ring
  rw [← e]
  exact second_digits

theorem pinned_jump_iff : (type_of% @Erdos251.erdos_251) ↔
    Irrational (ratio total (2*jumpRadius)) := by
  rw [ratio,pinned_jump.identity jump_positive]
  exact pinned_ratio_iff

theorem small_neighborhood (r : ℝ) (h : r < 2*jumpRadius) :
    bestClosed total r ≤ 4*jumpRadius := by
  have k := second_arc.ceiling
  rw [best_reflect] at k
  have d : deficit total Doubled.pivot.1=2*jumpRadius := by
    rw [deficit,jump_double.1,jump_double.2,jumpRadius,deficit,classicalTotal_eq,jumpTime]
    push_cast
    ring
  rw [d] at k
  exact (strict_order h).trans (by linarith only [k])

end Return251
#print axioms Return251.jump_positive
#print axioms Return251.prime_digits
#print axioms Return251.pinned_digits
#print axioms Return251.pinned_jump_iff
#print axioms Return251.small_neighborhood
