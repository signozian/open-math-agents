import EndpointTest
import TruePrefix
import PanelData

/-!
The integer coefficient 35 is sharp for the actual infinite series
through every denominator of size at most two to the 40,990.
All finite checks in this file are run by the kernel.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251 Panels

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem prime_box : Box classicalTotal literal (2^40) (2^82025) := by
  rw [← real_prefix]
  exact original_box (by decide +kernel)

theorem signed_finish : Straddle classicalTotal finish.1 finish.2 :=
  prime_box.straddle (by decide +kernel) (by decide +kernel)

theorem closed_price {b : ℕ} (l : 0 < b) (t : b ≤ 2^40990) :
    Separated 35 classicalTotal b := by
  have r : Regular seed := by unfold Regular Unity seed;decide
  exact range_from_endpoint rfl r Panels.all signed_finish l
    (lt_of_le_of_lt t (by decide +kernel))

theorem sharp_bits : sharp.2.log2 = 28305 := by
  have p : sharp.2 ≠ 0 := by decide +kernel
  have a : 28305 ≤ sharp.2.log2 := (Nat.le_log2 p).mpr (by decide +kernel)
  have b : sharp.2.log2 < 28306 := (Nat.log2_lt p).mpr (by decide +kernel)
  exact a.antisymm' (Nat.le_of_lt_succ b)

theorem coefficient_fails :
    ∃ b : ℕ, 2^28305 ≤ b ∧ b < 2^28306 ∧
      ∃ z : ℤ, (allowance 34 b:ℝ)*b*|(b:ℝ)*classicalTotal-z| < 1 := by
  refine ⟨sharp.2,by decide +kernel,by decide +kernel,(sharp.1:ℤ),?_⟩
  rw [Int.cast_natCast]
  apply prime_box.upper (by decide +kernel)
  rw [allowance,sharp_bits]
  decide +kernel

end Principal251
#print axioms Principal251.prime_box
#print axioms Principal251.signed_finish
#print axioms Principal251.closed_price
#print axioms Principal251.sharp_bits
#print axioms Principal251.coefficient_fails
