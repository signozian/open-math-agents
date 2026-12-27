import FiniteBand

/-!
The band forces a signed gap from the infinite series as soon as
at least one prime is removed. At higher multipliers the same
argument works with no omissions at all.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t n m : ℕ} {A : Finset ℕ}

def scaleError (n : ℕ) (x : ℝ) := (2:ℝ)^(2*n)*(classicalTotal-x)

def exceptional (t : ℕ) : Prop :=
  ∃ b y, ClosePoint classicalTotal t b y ∧
    T (2*(251*t)) ≤ 4*scaleError (251*t) y ∧ scaleError (251*t) y ≤ 2*T (2*(251*t))

theorem error_at_marker (n : ℕ) (y : ℝ) :
    scaleError n (back n y) = T (2*n) - (2:ℝ)^n*(y-reference n) := by
  rw [← remainder n,scaleError,two_mul,pow_add,mul_assoc,back_difference]
  ring

theorem signed_gap (p : 0 < m) (u : m < 2^n)
    (s : A ⊆ range n) (v : Hit n m A)
    (d : (2:ℝ)^n ≤ 6*2^A.card*m*reference (2*n)) :
    T (2*n) ≤ 4*scaleError n (back n (node n A n)) ∧
      scaleError n (back n (node n A n)) ≤ 2*T (2*n) := by
  have k := marker_radius (L:=m) (U:=m) p u.le s
    (show active n m m A from ⟨m,mem_Icc.mpr ⟨le_rfl,le_rfl⟩,v⟩)
  have a := d.trans (mul_le_mul_of_nonneg_left (finite_below (2*n)) (by positivity))
  have b := mul_le_mul_of_nonneg_right a (abs_nonneg (node n A n - reference n))
  have c := mul_le_mul_of_nonneg_right k (tail_height (2*n)).1
  have l : |(2:ℝ)^n*(node n A n-reference n)| ≤ (3/4)*T (2*n) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)]
    linarith only [b,c]
  rw [error_at_marker]
  constructor <;> linarith only [(abs_le.mp l).1,(abs_le.mp l).2,tail_two (2*n)]

theorem make_exception (h : 64 ≤ t) (p : 2^(250*t) ≤ m) (u : m < 2^(251*t))
    (s : A ⊆ range (251*t)) (v : Hit (251*t) m A)
    (b : first (251*t) A ≤ 2^(57*t))
    (d : (2:ℝ)^(251*t) ≤ 6*2^A.card*m*reference (2*(251*t))) : exceptional t :=
  ⟨_,_,close_from_hit h p u s v b,signed_gap (lt_of_lt_of_le (by positivity) p) u s v d⟩

theorem band_nonempty (h : 64 ≤ t) (p : atBand (251*t) m) (a : A ≠ ∅) :
    (2:ℝ)^(251*t) ≤ 6*2^A.card*m*reference (2*(251*t)) := by
  have v : (2:ℝ) ≤ 2^A.card :=
    le_self_pow₀ (by norm_num) (card_pos.mpr (nonempty_iff_ne_empty.mpr a)).ne'
  have z := mul_le_mul_of_nonneg_right v
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ((by norm_num : (0:ℝ) ≤ 1).trans (finite_one h)))
  linarith only [p.2,z]

end Interval251
#print axioms Interval251.error_at_marker
#print axioms Interval251.signed_gap
#print axioms Interval251.make_exception
#print axioms Interval251.band_nonempty
