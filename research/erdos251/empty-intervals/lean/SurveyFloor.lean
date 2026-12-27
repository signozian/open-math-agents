import SurveyBounds

/-!
The last tested row continues to give information at arbitrarily
late scales. With the external integer checks assumed, the record
is at least the smaller of its cap and the stated fixed power.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u b v : ℕ}

theorem SurveyRow.later (g : SurveyRow u) (l : u ≤ 20971520)
    (h : 64 ≤ t) (a : u ≤ t) : min (cutoff t) (2^(57*u)) ≤ recordGap t := by
  by_contra! bad
  obtain ⟨p,q⟩ := lt_min_iff.mp bad
  obtain ⟨d,y,s⟩ := witness_exists h p
  have grid : clears (2^(251*u)*d) y := s.grid.scale (dvd_mul_left _ _)
  have k := block_avoids g (row_size l) s.pos (s.price.trans q) le_rfl grid
  have z := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 251*u+(114*u+256) ≤ 501*t)) (abs_nonneg (classicalTotal-y))
  exact k.not_ge (z.trans (s.tiny h))

theorem Survey.last (g : Survey) : SurveyRow 20971520 :=
  g 22 (by decide) le_rfl 5 (by decide) le_rfl

theorem Survey.floor (g : Survey) (h : 64 ≤ t) :
    min (cutoff t) (2^(57*20971520)) ≤ recordGap t := by
  rcases le_total t 20971520 with a|a
  · rw [g.full_record h a]
    exact min_le_left _ _
  exact g.last.later le_rfl h a

theorem Survey.clearance (g : Survey) (s : 0 < b) (q : b ≤ 2^(57*20971520))
    (p : v ≤ 251*20971520) (z : ℤ) :
    1 < (2:ℝ)^(251*20971520+(114*20971520+256))*|((2^v*b:ℕ):ℝ)*classicalTotal-z| :=
  block_clearance g.last (row_size le_rfl) s q p z

theorem Survey.denominator (g : Survey) (s : 0 < b) (p : v ≤ 251*20971520)
    (e : clears (2^v*b) classicalTotal) : 2^(57*20971520) < b := by
  by_contra! q
  obtain ⟨z,c⟩ := e
  have h := g.clearance s q p z
  rw [c,sub_self,abs_zero,mul_zero] at h
  exact (by norm_num : ¬(1:ℝ)<0) h

end Interval251
#print axioms Interval251.SurveyRow.later
#print axioms Interval251.Survey.last
#print axioms Interval251.Survey.floor
#print axioms Interval251.Survey.clearance
#print axioms Interval251.Survey.denominator
