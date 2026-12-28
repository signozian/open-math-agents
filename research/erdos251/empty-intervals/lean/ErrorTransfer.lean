import PairedGaps

/-!
A hit of order zero gives a precise approximation to the
infinite value. One earlier scale is enough for the same fraction
to force hits at all multiples in that entire earlier band.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u m d : ℕ} {y : ℝ}

theorem finite_slack (h : 64 ≤ t) : 16*T (2*(251*t)) ≤ 17*reference (2*(251*t)) := by
  have a : (16:ℝ)*cap (251*(2*t)) ≤ 2^(2*t) := by
    exact_mod_cast growth (t:=2*t) (by omega)
  rw [show 251*(2*t)=2*(251*t) by omega] at a
  have w := a.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2*t ≤ 2*(251*t) by omega))
  have u : (16:ℝ)*(T (2*(251*t))-reference (2*(251*t))) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^(2*(251*t)) by positivity)
    linarith only [remainder (2*(251*t)),w,cap_upper (2*(251*t))]
  linarith only [u,finite_one h]

theorem from_empty (h : 64 ≤ t) (v : atBand (251*t) m) (a : Hit (251*t) m ∅) :
    |scaleError (251*t) (aim (251*t) ∅)| ≤ 3*T (2*(251*t)) := by
  let n := 251*t
  let y := aim (251*t) ∅
  have p : 0 < m := lt_of_lt_of_le (by positivity) (v.large h)
  have b : (m:ℝ)*|refSum n-y| ≤ radius n/8 := sharp_error p (v.small h).le a
  have l := mul_le_mul_of_nonneg_left (abs_sub_le classicalTotal (refSum n) y)
    (Nat.cast_nonneg (α:=ℝ) m)
  have k : (m:ℝ)*|classicalTotal-y| ≤ radius n/4 := by
    have q : (m:ℝ)*|classicalTotal-refSum n| ≤ radius n/8 := exact_cost h v
    linarith only [q,l,b]
  have c := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2^n by positivity)
  have d : 2^(n:ℕ)*m*|classicalTotal-y| ≤ (1:ℝ)/4 := by linarith only [c,radial n]
  have e : (2:ℝ)^n ≤ 12*m*T (2*n) :=
    v.2.trans (mul_le_mul_of_nonneg_left (finite_below _) (by positivity))
  have r := mul_le_mul_of_nonneg_right e (mul_nonneg
    (show (0:ℝ) ≤ 2^n by positivity) (abs_nonneg (classicalTotal-y)))
  have s := mul_le_mul_of_nonneg_right d (tail_height (2*n)).1
  change |(2:ℝ)^(2*n)*(classicalTotal-y)| ≤ 3*T (2*n)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*n)),
    show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add,two_mul]]
  linarith only [r,s]

theorem transfer_near (h : 64 ≤ t) (l : t < u) (r : 5*u ≤ 7*t)
    (a : |scaleError (251*u) y| ≤ 3*T (2*(251*u))) :
    32*|scaleError (251*t) y| ≤ T (2*(251*t)) := by
  have k : (524288:ℝ)*2^(2*(251*t)) ≤ 2^(2*(251*u)) := by
    rw [show (524288:ℝ)=2^19 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have z := mul_le_mul_of_nonneg_right k (abs_nonneg (classicalTotal-y))
  rw [scaleError,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*(251*u)))] at a
  rw [scaleError,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*(251*t)))]
  linarith only [a,z,height_change (by omega : 64 ≤ u) r,tail_two (2*(251*t))]

end Interval251
#print axioms Interval251.finite_slack
#print axioms Interval251.from_empty
#print axioms Interval251.transfer_near
