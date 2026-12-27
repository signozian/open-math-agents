import BlankCriterion

/-!
Use a finite reference computed from the prime labels up to 4n.
It provides a critical multiplier interval and distinguishes the
unedited order from every positive omission count.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t n m : ℕ}

def atBand (n m : ℕ) : Prop :=
  9*(m:ℝ)*reference (2*n) ≤ 2^n ∧ (2:ℝ)^n ≤ 12*m*reference (2*n)

theorem tail_two (n : ℕ) : 2 ≤ T n := by
  have v : 2 ≤ (p n:ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  exact v.trans (sub_nonneg.mp (G_nonneg n))

theorem finite_below (n : ℕ) : reference n ≤ T n := by
  have v : (0:ℝ) ≤ 2^n*(T n - reference n) := (remainder n).symm ▸ (tail_height _).1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by positivity))

theorem tail_finite (h : 64 ≤ t) : 8*T (2*(251*t)) ≤ 9*reference (2*(251*t)) := by
  have a : (16:ℝ)*cap (251*(2*t)) ≤ 2^(2*t) := by
    exact_mod_cast growth (t:=2*t) (by omega)
  rw [show 251*(2*t)=2*(251*t) by omega] at a
  have w := a.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*t ≤ 2*(251*t) by omega))
  have u : (16:ℝ)*(T (2*(251*t))-reference (2*(251*t))) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^(2*(251*t)) by positivity)
    linarith only [remainder (2*(251*t)),w,cap_upper (2*(251*t))]
  linarith only [u,tail_two (2*(251*t))]

theorem finite_one (h : 64 ≤ t) : 1 ≤ reference (2*(251*t)) := by
  linarith only [tail_finite h,tail_two (2*(251*t))]

theorem atBand.large (h : 64 ≤ t) (p : atBand (251*t) m) : 2^(250*t) ≤ m := by
  have a : (16:ℝ)*cap (251*t) ≤ 2^t := by exact_mod_cast growth h
  have b : 12*reference (2*(251*t)) ≤ (2:ℝ)^t := by
    linarith only [a,finite_below (2*(251*t)),cap_upper (251*t),finite_one h]
  have l := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) m)
  have v : (2:ℝ)^(250*t) ≤ m := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^t by positivity)
    rw [← pow_add,show 250*t+t=251*t by omega]
    linarith only [p.2,l]
  exact_mod_cast v

theorem atBand.small (h : 64 ≤ t) (p : atBand (251*t) m) : m < 2^(251*t) := by
  have z := mul_le_mul_of_nonneg_left (finite_one h) (Nat.cast_nonneg (α:=ℝ) m)
  have l : (m:ℝ) < 2^(251*t) := by
    linarith only [z,p.1,show (0:ℝ)<2^(251*t) by positivity]
  exact_mod_cast l

end Interval251
#print axioms Interval251.tail_two
#print axioms Interval251.finite_below
#print axioms Interval251.tail_finite
#print axioms Interval251.finite_one
#print axioms Interval251.atBand.large
#print axioms Interval251.atBand.small
