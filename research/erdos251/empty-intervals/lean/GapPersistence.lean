import SmallWitness

/-!
Paired tests at a fixed width persist from one scale to the next.
The preceding gap excludes the rational witness at a later ordinary
scale. The exceptional scales cannot occupy a whole pair.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u w : ℕ}

theorem next_width (v : w ≤ 2^(55*t)) (l : t < u) : 2*w ≤ 2^(55*u) := by
  apply (Nat.mul_le_mul_left 2 v).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem transfer_gap (h : 64 ≤ t) (l : t < u) (r : 5*u ≤ 7*t) (g : ¬exceptional u)
    (a : w ≤ 2^(55*t)) (p : Gap t w) : Gap u w := by
  by_contra b
  obtain ⟨j,k⟩ := no_gap_witness (by omega) g (next_width a l) b
  have v := gap_avoids h p (first_pos _ _) j (aim_cleared _ _)
  exact v.not_ge (transfer_near h l r k)

theorem pair_step (h : 64 ≤ t) (a : w ≤ 2^(55*t)) (p : PairGap t w) :
    PairGap (t+1) w := by
  rcases p with p|p
  · rcases adjacent (show 64 ≤ t+1 by omega) with g|g
    · exact Or.inl (transfer_gap h (by omega) (by omega) g a p)
    · exact Or.inr (transfer_gap h (by omega) (by omega) g a p)
  exact Or.inl p

theorem pair_later (h : 64 ≤ t) (l : t ≤ u) (a : w ≤ 2^(55*t)) (p : PairGap t w) :
    PairGap u w := by
  induction u,l using Nat.le_induction with
  | base => exact p
  | succ u hu ih =>
    exact pair_step (by omega) (a.trans (Nat.pow_le_pow_right (by decide) (by omega))) ih

end Interval251
#print axioms Interval251.next_width
#print axioms Interval251.transfer_gap
#print axioms Interval251.pair_step
#print axioms Interval251.pair_later
