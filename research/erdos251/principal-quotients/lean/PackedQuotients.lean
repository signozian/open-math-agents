import BlockProduct

/-!
Balanced evaluation of twenty-bit digits. An empty cell is the
identity. The soundness of this check holds for arbitrary inputs.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def decode : ℕ → ℕ → Panel
  | 0,w => singletonPanel w
  | n+1,w => (decode n (w%2^(20*2^n))).combine (decode n (w/2^(20*2^n)))

theorem decode_sound (n w : ℕ) : (decode n w).sound := by
  induction n generalizing w with
  | zero => exact singleton_sound w
  | succ n ih => exact (ih _).combine (ih _)

theorem packed_range {U V : Basis} {C : ℕ} (n w k : ℕ)
    (s : 2^k ≤ U.2.2)
    (d : (decode n w).peak+2 ≤ C*(k+1))
    (e : act U (decode n w).product = V) :
    Covers C U V := by
  have p : 0 < U.2.2 := lt_of_lt_of_le (by positivity) s
  have l := (Nat.le_log2 p.ne').mpr s
  rw [← e]
  exact decode_sound n w C U (d.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right l 1)))

end Principal251
#print axioms Principal251.decode_sound
#print axioms Principal251.packed_range
