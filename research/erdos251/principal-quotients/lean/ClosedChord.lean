import OddSaw

/-!
A difference of two odd sawteeth counts the interior of a closed
arc exactly and gives half weight to each of its proper endpoints.
Only the lower bound and the strict interior value are needed.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def inside (x r : ℝ) : Prop := ∃ z : ℤ, |x-z| ≤ r

def chord (x r : ℝ) := 2*r+saw (x-r)-saw (x+r)

variable {x r : ℝ}

theorem whole_chord (x : ℝ) : chord x (1/2) = 1 := by
  have e : x+1/2=x-1/2+((1:ℤ):ℝ) := by push_cast;ring
  rw [chord,e,saw_add]
  ring

theorem missed_chord (l : 0 ≤ r) (h : ¬ inside x r) : chord x r = 0 := by
  let z := ⌊x-r⌋
  have a : (z:ℝ) < x-r := by
    refine lt_of_le_of_ne (Int.floor_le _) ?_
    intro p
    exact h ⟨z,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have b : x+r < (z:ℝ)+1 := by
    by_contra! k
    have f : x-r < (z:ℝ)+1 := Int.lt_floor_add_one _
    apply h
    refine ⟨z+1,?_⟩
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [chord,← saw_sub (x-r) z,← saw_sub (x+r) z,
    saw_positive (by linarith) (by linarith),saw_positive (by linarith) (by linarith)]
  ring

theorem interior_chord (b : r ≤ 1/2) {z : ℤ} (h : |x-z| < r) : chord x r = 1 := by
  obtain ⟨s,t⟩ := abs_lt.mp h
  rw [chord,← saw_sub (x-r) z,← saw_sub (x+r) z,
    saw_negative (by linarith) (by linarith),saw_positive (by linarith) (by linarith)]
  ring

theorem hit_chord (b : r ≤ 1/2) (h : inside x r) :
    0 ≤ chord x r ∧ chord x r ≤ 1 := by
  obtain ⟨z,g⟩ := h
  rcases b.eq_or_lt with w|w
  · rw [w,whole_chord];exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨s,t⟩ := abs_le.mp g
  have h₁ : x-r-z ≤ saw (x-r) ∧ saw (x-r) ≤ x-r-z+1/2 := by
    rw [← saw_sub (x-r) z]
    rcases (show x-r-z ≤ 0 by linarith).eq_or_lt with a|a
    · rw [a,saw_zero];norm_num
    rw [saw_negative (by linarith) a]
    constructor <;> linarith
  have h₂ : x+r-z-1/2 ≤ saw (x+r) ∧ saw (x+r) ≤ x+r-z := by
    rw [← saw_sub (x+r) z]
    rcases (show 0 ≤ x+r-z by linarith).eq_or_lt with a|a
    · rw [← a,saw_zero];norm_num
    rw [saw_positive a (by linarith)]
    constructor <;> linarith
  unfold chord
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Principal251
#print axioms Principal251.whole_chord
#print axioms Principal251.missed_chord
#print axioms Principal251.interior_chord
#print axioms Principal251.hit_chord
