import SawEnergy

/-!
The number of centered lattice crossings is the length of the
reciprocal sum. Both the phase and the length are allowed to move.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def point (a t : ℝ) (n : ℕ) : ℝ := t+n*a

def turn (a t : ℝ) (n : ℕ) : ℕ :=
  (level a (point a t n)-level a t).toNat

def moved (a t : ℝ) := ((level a t:ℝ)-t)/a

def pulse (a t : ℝ) (n : ℕ) := ∑ i ∈ range n, 8*saw (point a t (i+1))

variable {a b t : ℝ} {j n : ℕ}

theorem pulse_add (a t : ℝ) (n : ℕ) :
    pulse a t (n+1) = pulse a t n + 8*saw (point a t (n+1)) :=
  sum_range_succ _ _

theorem point_add (a t : ℝ) (n : ℕ) : point a t (n+1) = point a t n+a := by
  simp [point,add_mul,add_assoc]

theorem turn_level (p : UnitStep a) (t : ℝ) (n : ℕ) :
    level a (point a t n) = level a t + (turn a t n:ℤ) := by
  have h : level a t ≤ level a (point a t n) :=
    Int.floor_mono (add_le_add_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) p.1.le)) _)
  unfold turn
  omega

theorem turn_real (p : UnitStep a) (t : ℝ) (n : ℕ) :
    offset a (point a t n) = offset a t + n*a-turn a t n := by
  rw [offset,turn_level p,offset,point]
  push_cast
  ring

theorem turn_bound (p : UnitStep a) (t : ℝ) (n : ℕ) :
    (turn a t n:ℝ) < n*a+1 := by
  linarith only [(offset_window a (point a t n)).1,(offset_window a t).2,turn_real p t n]

theorem turn_alternatives (p : UnitStep a) (t : ℝ) (n : ℕ) :
    turn a t (n+1) = turn a t n ∨ turn a t (n+1) = turn a t n + 1 := by
  have u : level a (point a t n) ≤ level a (point a t (n+1)) := by
    rw [point_add]
    apply Int.floor_mono
    linarith only [p.1]
  have v : level a (point a t (n+1)) ≤ level a (point a t n)+1 := by
    rw [point_add,level,level,← Int.floor_add_one]
    apply Int.floor_mono
    linarith only [p.2]
  rw [turn_level p,turn_level p] at u v
  omega

theorem turn_phase (p : UnitStep a) (e : 1/a=j+b) (t : ℝ) (n : ℕ) :
    saw (offset a (point a t n)/a) =
      -saw (point b (moved a t) (turn a t n)) := by
  rw [← saw_neg,turn_real p]
  have f : (offset a t + n*a-turn a t n)/a =
      -point b (moved a t) (turn a t n) + ((n:ℤ)-(turn a t n:ℤ)*j : ℤ) := by
    unfold point moved offset
    push_cast
    have pa := p.1
    rw [show b=1/a-j by linarith only [e]]
    field_simp
    ring
  rw [f,saw_add]

end Principal251
#print axioms Principal251.pulse_add
#print axioms Principal251.point_add
#print axioms Principal251.turn_level
#print axioms Principal251.turn_real
#print axioms Principal251.turn_bound
#print axioms Principal251.turn_alternatives
#print axioms Principal251.turn_phase
