import Progressions

/-!
The divisor cutoff and the history length may be chosen together in
each band. All tests are rational numbers. The conclusion is the exact
pinned statement of Erdos Problem 251, conditional on one upper bound.
-/

noncomputable section
namespace Spectrum251
open Finset Remote251 Response251 Real Filter
open Boundary251 (multiplier positive band_prime)

def precision (j m : ℕ) := width j + (2*m+5)
def threshold (m : ℕ) : ℝ := 1/(2*4^m)

def allowed (j a m : ℕ) : Prop :=
  0 < a ∧ 8*a ≤ j ∧ 60*j ≤ a*m ∧ m ≤ 60*j

def statistic (j a m : ℕ) :=
  block a (2^j) (2^j) (precision j m) (multiplier j) / (2:ℝ)^j

theorem fits (j m : ℕ) (hj : 16 ≤ j) (hm : m ≤ 60*j) :
    precision j m ≤ 2^j := by
  have high : 122*j+10 ≤ 2^j := by
    clear hm
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  have h := Nat.log2_le_self j
  have h' := Nat.log2_le_self (j.log2+1)
  unfold precision width
  omega

theorem exp_above (j a m : ℕ) (ha : 0 < a) (hm : 60*j ≤ a*m) :
    1/(4:ℝ)^m ≤ exp (-(2/(a:ℝ))*(30*j)) := by
  have one : exp 1 ≤ 4 := by linarith only [exp_one_lt_d9]
  have low := one_div_le_one_div_of_le (pow_pos (exp_pos _) m)
    (pow_le_pow_left₀ (exp_pos _).le one m)
  rw [← exp_nat_mul,mul_one,one_div (exp _),← exp_neg] at low
  refine low.trans (exp_le_exp.mpr ?_)
  have cmp : 60*(j:ℝ) ≤ a*m := by exact_mod_cast hm
  field_simp
  linarith only [cmp]

theorem cost_below (j m : ℕ) (hj : 8 ≤ j) :
    (budget j:ℝ)/((2:ℝ)^precision j m/multiplier j) <
        (2:ℝ)^j * threshold m := by
  have h := Advantage251.fine_error j hj
  have pos : 1 ≤ (multiplier j:ℝ) := by exact_mod_cast positive j
  have small : 15/(multiplier j:ℝ) ≤ 15 := by
    rw [div_le_iff₀ (by linarith only [pos])]
    linarith
  have shape : (2:ℝ)^precision j m/multiplier j =
      ((2:ℝ)^width j/multiplier j)*(4^m*32) := by
    rw [precision,pow_add,pow_add,pow_mul]
    norm_num
    ring
  rw [shape,div_mul_eq_div_div]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_lt ?_
  unfold threshold
  have claim := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 2^j by positivity)
  refine (div_le_div_of_nonneg_right claim (by positivity)).trans_lt ?_
  field_simp
  norm_num

theorem rational_lower (j a m : ℕ) (hj : 16 ≤ j) (ok : allowed j a m)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    threshold m < statistic j a m := by
  obtain ⟨ap,size,enough,bound⟩ := ok
  have sum : (∑ i ∈ range (2^j), G (2^j+i)) ≤ (budget j:ℝ) := by
    simpa only [Nat.add_zero] using band_mass j 0 (by omega) (Nat.zero_le _)
  have lower := block_lower a (2^j) (2^j) (precision j m) (multiplier j)
    (30*j) (budget j) ap (pow_le_pow_right₀ (by decide) size) (fits j m hj bound)
    (positive j) integral sum (by push_cast; linarith only [band_prime j (by omega)])
  push_cast at lower
  have c := cost_below j m (by omega)
  have e := mul_le_mul_of_nonneg_left (exp_above j a m ap enough)
    (show (0:ℝ) ≤ 2^j by positivity)
  have id : 1/(4:ℝ)^m = 2*threshold m := by unfold threshold; ring
  rw [id] at e
  rw [statistic,lt_div_iff₀ (by positivity)]
  linarith only [lower,c,e]

def SmallBias : Prop :=
  ∀ N : ℕ, ∃ j ≥ N, ∃ a m : ℕ, allowed j a m ∧ statistic j a m ≤ threshold m

theorem pinned (hw : SmallBias) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hl⟩ := eventually_atTop.1 (Advantage251.scheduled_integral fail)
  obtain ⟨j,hj,a,m,ok,small⟩ := hw (max 16 L)
  exact (not_lt_of_ge small) (rational_lower j a m (by omega) ok (hl _ (by omega)))

#print axioms Spectrum251.fits
#print axioms Spectrum251.rational_lower
#print axioms Spectrum251.pinned
end Spectrum251
