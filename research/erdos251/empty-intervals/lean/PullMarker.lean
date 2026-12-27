import GoodRun

/-!
Pull the marker back to the origin by restoring the ordinary prime
prefix. A multiplier near the top of the dyadic range supplies
the required precision even when the mask omits arbitrary positions.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {n t b m : ℕ} {x : ℝ} {A : Finset ℕ}

def back (n : ℕ) (x : ℝ) := (x + pre n)/2^n

theorem back_clear (h : clears b x) : clears (2^n*b) (back n x) := by
  obtain ⟨a,e⟩ := h
  refine ⟨a+b*(pre n:ℤ),?_⟩
  rw [back]
  push_cast
  rw [mul_assoc,mul_left_comm ((2:ℝ)^n), mul_div_cancel₀ _ (by positivity),mul_add,e]

theorem back_difference (n : ℕ) (x : ℝ) :
    (2:ℝ)^n*(classicalTotal - back n x) = T n-x := by
  rw [back,mul_sub,mul_div_cancel₀ _ (by positivity),T,← classicalTotal_eq]
  ring

theorem growth (h : 64 ≤ t) : 16*cap (251*t) ≤ 2^t := by
  induction t,h using Nat.le_induction with
  | base => norm_num [cap]
  | succ t ht ih =>
    rw [pow_succ]
    unfold cap at *
    nlinarith only [ih,ht,Nat.mul_le_mul ht (le_refl t)]

theorem remainder (n : ℕ) :
    (2:ℝ)^n*(T n - reference n) = T (2*n) := by
  have z := below_cut (show n ≤ 2*n by omega) (empty_subset (range n))
  rw [bare_length,show 2*n-n=n by omega] at z
  rw [reference,expand_walk,bare_length,refSum,z,radius]
  field_simp
  ring

theorem unshifted (h : 64 ≤ t) :
    (2:ℝ)^(250*t)*|T (251*t)-reference (251*t)| ≤ 1/16 := by
  have lo := congrArg abs (remainder (251*t))
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(251*t)),
    abs_of_nonneg (tail_height _).1,
    show 251*t=250*t+t by omega] at lo
  have eq : (2:ℝ)^(250*t)*2^t*|T (251*t)-reference (251*t)| = T (2*(251*t)) := by
    rw [← pow_add,show 250*t+t=251*t by omega]
    simpa only [show 250*t+t=251*t by omega] using lo
  have y : (16:ℝ)*cap (251*t) ≤ 2^t := by exact_mod_cast growth h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^t by positivity)
  linarith only [eq,y,cap_upper (251*t)]

theorem visible (p : 2^(250*t) ≤ m) (u : m < 2^(251*t))
    (s : A ⊆ range (251*t)) (h : Hit (251*t) m A) :
    (2:ℝ)^(250*t)*|node (251*t) A (251*t)-reference (251*t)| ≤ 1/8 := by
  have b := marker_radius (L:=2^(250*t)) (U:=m) (by positivity) u.le s
    (show active (251*t) (2^(250*t)) m A from ⟨m,mem_Icc.mpr ⟨p,le_rfl⟩,h⟩)
  push_cast at b
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=A.card))) (abs_nonneg _)).trans b

end Interval251
#print axioms Interval251.back_clear
#print axioms Interval251.back_difference
#print axioms Interval251.growth
#print axioms Interval251.remainder
#print axioms Interval251.unshifted
#print axioms Interval251.visible
