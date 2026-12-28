import ShiftedSaw

/-!
Exact reciprocity for any length, any real phase and either
rational or irrational step, with the zero value at integral points.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

variable {a b : ℝ} {j : ℕ}

theorem offset_change (p : UnitStep a) (t : ℝ) (n : ℕ) :
    offset a (point a t n) + a + turn a t n =
      offset a (point a t (n+1)) + turn a t (n+1) := by
  rw [turn_real p,turn_real p]
  push_cast
  ring

theorem shifted_reciprocity (p : UnitStep a) (e : 1/a=j+b)
    (t : ℝ) (n : ℕ) :
    pulse a t n =
      energy a (offset a (point a t n)) - energy a (offset a t) -
        pulse b (moved a t) (turn a t n) := by
  induction n with
  | zero => simp [pulse,turn,point]
  | succ n ih =>
    rw [pulse_add,ih]
    have c := offset_change p t n
    have q := offset_window a (point a t n)
    have w := offset_window a (point a t (n+1))
    have r : saw (offset a (point a t (n+1))) = saw (point a t (n+1)) := saw_sub _ _
    rcases turn_alternatives p t n with k|k
    · rw [k] at c ⊢
      have f : offset a (point a t (n+1))-a = offset a (point a t n) := by linarith only [c]
      have g := energy_stay p (by linarith only [q.1,c]) w.2
      rw [f,r] at g
      linarith only [g]
    rw [k] at c ⊢
    push_cast at c
    have f : offset a (point a t (n+1))+1-a = offset a (point a t n) := by linarith only [c]
    have g := energy_jump p w.1 (by linarith only [q.2,c])
    rw [f,r,turn_phase p e,k] at g
    rw [pulse_add]
    linarith only [g]

theorem pulse_bound (p : UnitStep a) (e : 1/a=j+b) (t : ℝ) (n : ℕ) :
    |pulse a t n| ≤ 1/a + |pulse b (moved a t) (turn a t n)| := by
  rw [shifted_reciprocity p e]
  apply le_trans (abs_sub _ _)
  apply add_le_add_left
  obtain ⟨c,d⟩ := energy_range p (point a t n)
  obtain ⟨f,g⟩ := energy_range p t
  rw [abs_le]
  constructor <;> linarith only [c,d,f,g]

theorem pulse_trivial (a t : ℝ) (n : ℕ) : |pulse a t n| ≤ 4*n := by
  induction n with
  | zero => simp [pulse]
  | succ n ih =>
    rw [pulse_add]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    push_cast
    linarith only [ih,saw_size (point a t (n+1))]

end Principal251
#print axioms Principal251.offset_change
#print axioms Principal251.shifted_reciprocity
#print axioms Principal251.pulse_bound
#print axioms Principal251.pulse_trivial
