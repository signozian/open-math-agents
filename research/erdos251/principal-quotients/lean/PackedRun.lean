import PanelCost

/-!
A panel checks its endpoint matrix, number of digits, total
charge, peak digit and a power of two below the starting denominator.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

theorem packed_run {U V : Basis} {C D z y i : ℕ} (n data k : ℕ)
    (p : 2^k ≤ U.2.2)
    (a : (decode n data).peak+2 ≤ C*(k+1))
    (d : y+17 ≤ 4*D*(k+1))
    (w : z+(meter n data).1=y ∧ (meter n data).2=i)
    (e : act U (decode n data).product = V) :
    Run C D U V z y i := by
  have s : 0 < U.2.2 := lt_of_lt_of_le (by positivity) p
  have r := Nat.add_le_add_right ((Nat.le_log2 s.ne').mpr p) 1
  rw [← e,← w.1,← w.2]
  apply costs_sound
  · exact a.trans (Nat.mul_le_mul_left _ r)
  rw [w.1]
  exact d.trans (Nat.mul_le_mul_left _ r)

end Principal251
#print axioms Principal251.packed_run
