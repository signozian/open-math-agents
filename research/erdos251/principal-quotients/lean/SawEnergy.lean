import OddSaw

/-!
The midpoint choice turns the reciprocal correction into a
quadratic whose full oscillation is the reciprocal step size.
We scale the sawtooth by eight throughout the recursion.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def UnitStep (a : ℝ) := 0 < a ∧ a < 1

def energy (a u : ℝ) := (2*u+a-1)^2/a

def level (a x : ℝ) : ℤ := ⌊x+a/2⌋

def offset (a x : ℝ) : ℝ := x-level a x

variable {a x u : ℝ}

theorem offset_window (a x : ℝ) :
    -a/2 ≤ offset a x ∧ offset a x < 1-a/2 := by
  unfold offset level
  constructor <;> linarith only [Int.floor_le (x+a/2),Int.lt_floor_add_one (x+a/2)]

theorem energy_range (h : UnitStep a) (x : ℝ) :
    0 ≤ energy a (offset a x) ∧ energy a (offset a x) ≤ 1/a := by
  obtain ⟨l,r⟩ := offset_window a x
  have e : (2*offset a x+a-1)^2 ≤ (1:ℝ)^2 := by
    rw [sq_le_sq,abs_one,abs_le]
    constructor <;> linarith only [l,r]
  rw [one_pow] at e
  exact ⟨div_nonneg (sq_nonneg _) h.1.le,div_le_div_of_nonneg_right e h.1.le⟩

theorem energy_stay (h : UnitStep a) (l : a/2 ≤ u) (r : u < 1-a/2) :
    8*saw u = energy a u - energy a (u-a) := by
  have p := h.1
  rw [saw_positive (by linarith) (by linarith)]
  unfold energy
  field_simp
  ring

theorem jump_shift (h : UnitStep a) (l : -a/2 ≤ u) (r : u < a/2) :
    saw u - saw (u/a) = u-u/a := by
  obtain ⟨p,t⟩ := h
  rcases lt_trichotomy u 0 with f|f|f
  · rw [saw_negative (by linarith : -1 < u) f,
      saw_negative ((lt_div_iff₀ p).mpr (by linarith)) (div_neg_of_neg_of_pos f p)]
    ring
  · simp [f]
  rw [saw_positive f (by linarith),saw_positive (div_pos f p)
    ((div_lt_iff₀ p).mpr (by linarith))]
  ring

theorem energy_jump (h : UnitStep a) (l : -a/2 ≤ u) (r : u < a/2) :
    8*saw u = energy a u - energy a (u+1-a) + 8*saw (u/a) := by
  have p := h.1
  have f : energy a u - energy a (u+1-a) = 8*(u-u/a) := by
    unfold energy
    field_simp
    ring
  rw [f]
  linarith only [jump_shift h l r]

end Principal251
#print axioms Principal251.offset_window
#print axioms Principal251.energy_range
#print axioms Principal251.energy_stay
#print axioms Principal251.jump_shift
#print axioms Principal251.energy_jump
