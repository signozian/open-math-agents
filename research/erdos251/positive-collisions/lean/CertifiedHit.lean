import LocalRanks

/-!
A fully kernel-checked positive occurrence. We have two possible
prime scales and three possible binary word lengths, all covered
by the exact arithmetic in WitnessArithmetic.
-/
noncomputable section
namespace Collision251
open Remote251 Lucas

theorem short_occurrence :
    ∃ n : ℕ, 16000000000000000 ≤ n ∧ n ≤ 41125901746842624 ∧ success n := by
  obtain ⟨i,l,a⟩ := InnerLeft.run0.occurs
  obtain ⟨j,r,b⟩ := InnerRight.run0.occurs
  have s : InBand i := by unfold InBand; rw [l]; norm_num
  have t : InBand j := by unfold InBand; rw [r]; norm_num
  have ranks := pair_bounds s t (by rw [l,r]; norm_num)
  refine ⟨j,t.rank.1,t.rank.2,i,j,ranks.1,?_⟩
  rw [inner_lengths.1] at a
  rw [inner_lengths.2] at b
  have w := t.width_cases
  rw [table_distance a b (show width j ≤ 256 by omega)]
  apply safe_to_within t
  rcases w with w|w|w
  · rw [w]; exact inner216
  · rw [w]; exact inner220
  · rw [w]; exact inner224

theorem outer_occurrence :
    ∃ n : ℕ, 16000000000000000 ≤ n ∧ n ≤ 41125901746842624 ∧ TripleTest n := by
  obtain ⟨i,l,a⟩ := OuterLeft.run0.occurs
  obtain ⟨j,r,b⟩ := OuterRight.run0.occurs
  have s : InBand i := by unfold InBand; rw [l]; norm_num
  have t : InBand j := by unfold InBand; rw [r]; norm_num
  have ranks := pair_bounds s t (by rw [l,r]; norm_num)
  refine ⟨j,t.rank.1,t.rank.2,i,j,ranks.2,?_⟩
  rw [outer_lengths.1] at a
  rw [outer_lengths.2] at b
  have w := t.power_cases
  unfold GoodWord
  rw [table_residue a b (show power j+1 ≤ 256 by omega),r]
  rcases w with w|w
  · rw [w,outer104]
    refine ⟨by norm_num,800000000000000119,920000000000000119,621301041749289197,
      prime800000000000000119,prime920000000000000119,prime621301041749289197,?_⟩
    rw [r]
    norm_num
  · rw [w,outer105]
    refine ⟨by norm_num,800000000000000119,920000000000000467,482602106375765839,
      prime800000000000000119,prime920000000000000467,prime482602106375765839,?_⟩
    rw [r]
    norm_num

theorem root_lower {q : ℚ} (eq : classicalTotal=(q:ℝ)) :
    3200000000000000 ≤ q.den := by
  obtain ⟨n,u,_,hit⟩ := short_occurrence
  have t := late_hit_bound (by omega) hit eq
  omega

end Collision251
#print axioms Collision251.short_occurrence
#print axioms Collision251.outer_occurrence
#print axioms Collision251.root_lower
