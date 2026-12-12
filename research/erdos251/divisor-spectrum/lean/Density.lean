import PowerLevel

/-!
A lower count of small real heights supplies a stronger signal.
The finite inequalities here isolate the dependence on that count.
-/

noncomputable section
namespace Spectrum251
open Finset Remote251 Response251 Real Filter
open Boundary251 (multiplier positive)

/-- The indicator uses only the starting heights in the current band. -/
def low (r j i : ℕ) : ℝ :=
  if 32*r*G (2^j+i) ≤ j then 1 else 0

def countLow (r j : ℕ) := ∑ i ∈ range (2^j), low r j i

def Abundant : Prop :=
  ∀ r : ℕ, 0 < r → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ j : ℕ in atTop, c*(2:ℝ)^j ≤ countLow r j

def compatible (r j a m : ℕ) : Prop :=
  0 < a ∧ 8*a ≤ j ∧ j ≤ r*a*m ∧ m ≤ 60*j

theorem height_lower (r j a m i : ℕ) (rp : 0 < r) (ap : 0 < a)
    (b : j ≤ r*a*m) :
    low r j i*exp (-(m:ℝ)/16) ≤ exp (-(2/(a:ℝ))*G (2^j+i)) := by
  unfold low
  split_ifs with h
  · rw [one_mul,exp_le_exp]
    have w : (j:ℝ) ≤ r*a*m := by exact_mod_cast b
    have rr : 0 < (r:ℝ) := by positivity
    field_simp
    apply (mul_le_mul_iff_right₀ rr).mp
    linarith only [h,w]
  · rw [zero_mul]
    exact (exp_pos _).le

theorem counted (r j a m : ℕ) (rp : 0 < r) (hj : 16 ≤ j)
    (ok : compatible r j a m) (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    countLow r j * exp (-(m:ℝ)/16) - (2:ℝ)^j * threshold m <
      block a (2^j) (2^j) (precision j m) (multiplier j) := by
  obtain ⟨ap,size,enough,bound⟩ := ok
  have fit := fits j m hj bound
  have past : 2^(8*a) ≤ (2:ℕ)^j := pow_le_pow_right₀ (by decide) size
  have le (i : ℕ) :
      low r j i * exp (-(m:ℝ)/16) - G (2^j+i)/((2:ℝ)^precision j m/multiplier j) ≤
        observed a (2^j+i) (precision j m) (multiplier j) := by
    refine le_trans ?_ ((contrast_lower a (2^j+i) (precision j m) (multiplier j)
      ap (by omega) (positive j) integral).trans (contrast_le_observed _ _ _ _ ap (by omega)))
    exact sub_le_sub_left' (height_lower _ _ _ _ _ rp ap enough) _
  have s := sum_le_sum (s:=range (2^j)) (fun i _ => le i)
  rw [sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div] at s
  have t : (∑ i ∈ range (2^j), G (2^j+i)) ≤ (budget j:ℝ) := by
    simpa only [Nat.add_zero] using band_mass j 0 (by omega) (Nat.zero_le _)
  have cost := (div_le_div_of_nonneg_right t
    (show 0 ≤ (2:ℝ)^precision j m/multiplier j by positivity)).trans_lt (cost_below j m (by omega))
  exact (sub_lt_sub_left cost _).trans_le s
  where
    sub_le_sub_left' {x y : ℝ} (h : x ≤ y) (z : ℝ) : x-z ≤ y-z := by linarith

theorem slow (c : ℝ) (cp : 0 < c) (m : ℕ) (big : 8 ≤ c*m) :
    1/(2:ℝ)^m + threshold m ≤ c*exp (-(m:ℝ)/16) := by
  have small : threshold m ≤ 1/(2:ℝ)^m := by
    unfold threshold
    apply one_div_le_one_div_of_le (by positivity)
    have b : (2:ℝ)^m ≤ 4^m := by gcongr; norm_num
    linarith only [b,show (0:ℝ) ≤ 4^m by positivity]
  apply le_trans (add_le_add_right small _)
  rw [← two_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have shape : (2:ℝ)^m = exp ((m:ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [shape,mul_assoc,← exp_add]
  have logtwo : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have k := mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (α:=ℝ) m)
  have v := add_one_le_exp (-(m:ℝ)/16+m*log 2)
  have b : (m:ℝ)/4 ≤ exp (-(m:ℝ)/16+m*log 2) := by
    linarith only [k,v,Nat.cast_nonneg (α:=ℝ) m]
  exact le_trans (by linarith only [big]) (mul_le_mul_of_nonneg_left b cp.le)

theorem signal (r j a m : ℕ) (c : ℝ) (rp : 0 < r) (cp : 0 < c) (hj : 16 ≤ j)
    (ok : compatible r j a m) (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z)
    (many : c*(2:ℝ)^j ≤ countLow r j) (big : 8 ≤ c*m) :
    1/(2:ℝ)^m < statistic j a m := by
  have x := mul_le_mul_of_nonneg_right (slow c cp m big) (show (0:ℝ) ≤ 2^j by positivity)
  have y := mul_le_mul_of_nonneg_right many (exp_pos (-(m:ℝ)/16)).le
  have z := counted r j a m rp hj ok integral
  rw [statistic,lt_div_iff₀ (by positivity)]
  linarith only [x,y,z]

#print axioms Spectrum251.counted
#print axioms Spectrum251.slow
#print axioms Spectrum251.signal
end Spectrum251
