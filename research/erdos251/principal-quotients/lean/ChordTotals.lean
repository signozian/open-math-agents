import ClosedChord
import ShiftedSaw

/-!
An arbitrary real phase absorbs both the starting integer and
the center. This gives simultaneous estimates for all choices.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def tally (a t r : ℝ) (M : ℕ) : ℕ :=
  ((range M).filter (fun i => inside (point a t (i+1)) r)).card

def smoothed (a t r : ℝ) (M : ℕ) := ∑ i ∈ range M, chord (point a t (i+1)) r

variable {a t r R : ℝ} {M : ℕ}

theorem tally_sum (a t r : ℝ) (M : ℕ) :
    (tally a t r M:ℝ) = ∑ i ∈ range M, if inside (point a t (i+1)) r then (1:ℝ) else 0 := by
  simp [tally]

theorem tally_trivial (a t r : ℝ) (M : ℕ) : (tally a t r M:ℝ) ≤ M := by
  unfold tally
  exact_mod_cast (card_filter_le (range M) (fun i => inside (point a t (i+1)) r)).trans (card_range M).le

theorem smooth_lower (l : 0 ≤ r) (h : r ≤ 1/2) :
    smoothed a t r M ≤ tally a t r M := by
  rw [tally_sum]
  apply sum_le_sum
  intro i _
  split_ifs with e
  · exact (hit_chord h e).2
  exact (missed_chord l e).le

theorem smooth_upper (l : 0 ≤ r) (h : r < R) (k : R ≤ 1/2) :
    (tally a t r M:ℝ) ≤ smoothed a t R M := by
  rw [tally_sum]
  apply sum_le_sum
  intro i _
  split_ifs with e
  · obtain ⟨z,d⟩ := e
    exact (interior_chord k (d.trans_lt h)).ge
  by_cases f : inside (point a t (i+1)) R
  · exact (hit_chord k f).1
  exact (missed_chord (l.trans h.le) f).ge

theorem smooth_total (a t r : ℝ) (M : ℕ) :
    8*(smoothed a t r M-2*r*M) = pulse a (t-r) M-pulse a (t+r) M := by
  have f (i : ℕ) : point a t (i+1)-r = point a (t-r) (i+1) := by unfold point;ring
  have g (i : ℕ) : point a t (i+1)+r = point a (t+r) (i+1) := by unfold point;ring
  simp only [smoothed,chord,f,g,sum_sub_distrib,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,pulse,← mul_sum]
  ring

end Principal251
#print axioms Principal251.tally_sum
#print axioms Principal251.tally_trivial
#print axioms Principal251.smooth_lower
#print axioms Principal251.smooth_upper
#print axioms Principal251.smooth_total
