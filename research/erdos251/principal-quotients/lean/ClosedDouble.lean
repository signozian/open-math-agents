import ClosedPrice
import DoubleData

/-!
The integer coefficient 18 is sharp for the actual zero-based infinite series
through every denominator of size at most two to the 40,989.
All finite checks in this file are run by the kernel.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

open Remote251 Doubled

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem doubled_box : Box total (2*literal) (2*2^40) (2^82025) := by
  obtain ⟨h,l,u⟩ := prime_box
  have y : total = 2*classicalTotal := by rw [classicalTotal_eq];ring
  rw [y]
  refine ⟨h,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (by norm_num)
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left u (by norm_num)

theorem signed_double : Straddle total finish.1 finish.2 :=
  doubled_box.straddle (by decide +kernel) (by decide +kernel)

theorem closed_double {b : ℕ} (l : 0 < b) (t : b ≤ 2^40989) :
    Separated 18 total b := by
  have r : Regular seed := by unfold Regular Unity seed;decide
  exact range_from_endpoint rfl r Doubled.all signed_double l
    (lt_of_le_of_lt t (by decide +kernel))

theorem double_bits : sharp.2.log2 = 28305 := by
  have p : sharp.2 ≠ 0 := by decide +kernel
  have a : 28305 ≤ sharp.2.log2 := (Nat.le_log2 p).mpr (by decide +kernel)
  have b : sharp.2.log2 < 28306 := (Nat.log2_lt p).mpr (by decide +kernel)
  exact a.antisymm' (Nat.le_of_lt_succ b)

theorem double_fails :
    ∃ b : ℕ, 2^28305 ≤ b ∧ b < 2^28306 ∧
      ∃ z : ℤ, (allowance 17 b:ℝ)*b*|(b:ℝ)*total-z| < 1 := by
  refine ⟨sharp.2,by decide +kernel,by decide +kernel,(sharp.1:ℤ),?_⟩
  rw [Int.cast_natCast]
  apply doubled_box.upper (by decide +kernel)
  rw [allowance,double_bits]
  decide +kernel

end Principal251
#print axioms Principal251.doubled_box
#print axioms Principal251.signed_double
#print axioms Principal251.closed_double
#print axioms Principal251.double_bits
#print axioms Principal251.double_fails
