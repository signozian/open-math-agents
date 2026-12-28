import ScanBits
import TruePrefix

/-!
For 65,536 consecutive positions of the pinned prime word, only
one position can start with eighteen equal bits after the first bit.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

open Principal251

def lowWord := literal / 2^16470

set_option exponentiation.threshold 262144
set_option maxHeartbeats 1200000
theorem scan :
    ((anyAt lowWord 17 % 2^65536) ||| 2^8057) = 2^65536-1 ∧
    allAt lowWord 17 % 2^65536=0 := by
  decide +kernel

theorem unequal {n : ℕ} (u : n < 65536) (v : n ≠ 57478) :
    0 < literal/2^(82024-n-19) % 2^18 ∧
      literal/2^(82024-n-19) % 2^18 < 2^18-1 := by
  let j := 65535-n
  have a : j < 65536 := by unfold j;omega
  have b : 8057 ≠ j := by unfold j;omega
  have t := congrArg (fun w : ℕ => w.testBit j) scan.1
  have s := congrArg (fun w : ℕ => w.testBit j) scan.2
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one,decide_eq_true a,decide_eq_false b,Bool.or_false,
    Bool.true_and] at t
  simp at s
  have k := not_constant t s
  unfold lowWord at k
  rw [Nat.div_div_eq_div_mul,← pow_add,show 16470+j=82024-n-19 by unfold j;omega] at k
  exact k

end Parity251
#print axioms Parity251.scan
#print axioms Parity251.unequal
