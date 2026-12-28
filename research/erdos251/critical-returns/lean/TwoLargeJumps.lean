import PriceJump
import PrimeEnvelope

/-!
A 28,306-bit denominator is common to the two jumps. Enlarging
the open arc by just its two endpoints changes its best return
frequency by a factor exceeding 486,959 or 243,479, respectively.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def jumpTime := Panels.pivot.1.2
def jumpRadius := deficit classicalTotal Panels.pivot.1

theorem jump_bits : 2^28305 ≤ jumpTime ∧ jumpTime < 2^28306 := by decide +kernel

theorem jump_double : Doubled.pivot.1.2=jumpTime ∧
    Doubled.pivot.1.1=2*Panels.pivot.1.1 := by decide +kernel

theorem standard_jump : Jump classicalTotal jumpRadius jumpTime 973919 := by
  have g : Regular Panels.seed := start_regular 3
  have h := (Panels.early.regular g).1
  exact jump_box (v:=Panels.pivot.1) prime_box (by decide)
    (by decide +kernel) h (by decide +kernel) (by decide +kernel)

theorem pinned_jump : Jump total (2*jumpRadius) jumpTime 486959 := by
  have g : Regular Doubled.seed := start_regular 7
  have h := (Doubled.early.regular g).1
  have t : Jump total (deficit total Doubled.pivot.1) Doubled.pivot.1.2 486959 :=
    jump_box (v:=Doubled.pivot.1) doubled_box (by decide)
      (by decide +kernel) h (by decide +kernel) (by decide +kernel)
  have e : deficit total Doubled.pivot.1=2*jumpRadius := by
    rw [deficit,jump_double.1,jump_double.2,jumpRadius,deficit,classicalTotal_eq,jumpTime]
    push_cast
    ring
  rwa [e,jump_double.1] at t

end Return251
#print axioms Return251.jump_bits
#print axioms Return251.jump_double
#print axioms Return251.standard_jump
#print axioms Return251.pinned_jump
