import ClockPulse

/-!
For any positive integer a use the centered divisibility test through
2^(8a) and a pulse with ratio a/(a+1). The statistic can be evaluated
one integer at a time using just earlier primes and small divisors of
that integer. Summation by gaps is a convenient indexing convention.
-/

noncomputable section
namespace Spectrum251
open Finset Remote251 Response251 Real

def observed (a e k d : ℕ) :=
  ∑ i ∈ range (g e), pulse a (deadline e k d) (i+1) * test (2^(8*a)) (p e+(i+1))

def block (a s l k d : ℕ) := ∑ i ∈ range l, observed a (s+i) k d

theorem contrast_le_observed (a e k d : ℕ) (ap : 0 < a) (past : 2^(8*a) ≤ e) :
    contrast a (deadline e k d) (g e) ≤ observed a e k d := by
  let D := deadline e k d
  let F (i : ℕ) := pulse a D (i+1)*(test (2^(8*a)) (p e+(i+1))+rate a)
  have nn (i : ℕ) : 0 ≤ F i := mul_nonneg (pulse_nonneg _ _ _) (base_rate a _ ap)
  have last : g e-1+1 = g e := Nat.sub_add_cancel (g_pos e)
  have pe : p e + g e = p (e+1) := Nat.add_sub_of_le (p_strictMono.monotone (by omega))
  have top : 2^(8*a) < p (e+1) := (show 2^(8*a)<e+1 by omega).trans_le
    (p_strictMono.id_le (e+1))
  have main : pulse a D (g e) ≤ F (g e-1) := by
    unfold F
    rw [last,pe]
    exact le_mul_of_one_le_right (pulse_nonneg _ _ _)
      (prime_rate a (p (e+1)) ap (Nat.prime_nth_prime _) top)
  have inc : g e - 1 ∈ range (g e) := mem_range.mpr (by omega)
  have h := main.trans (single_le_sum (f:=F) (fun i _ => nn i) inc)
  unfold F at h
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul] at h
  unfold contrast observed
  rw [sub_le_iff_le_add,mul_comm (rate a)]
  exact h

theorem block_lower (a s l k d : ℕ) (M B : ℝ)
    (ap : 0 < a) (past : 2^(8*a) ≤ s) (hs : k ≤ s) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z)
    (total : (∑ i ∈ range l, G (s+i)) ≤ B) (calibration : B ≤ l*M) :
    (l:ℝ)*exp (-(2/(a:ℝ))*M) - B / ((2:ℝ)^k/d) ≤ block a s l k d := by
  let t : ℝ := 2/a
  have cmp (i : ℕ) :
      exp (-t*M)*((t*M+1)-t*G (s+i)) - G (s+i)/((2:ℝ)^k/d) ≤
        observed a (s+i) k d :=
    (sub_le_sub_left' (Intensity251.tangent t M _) _).trans
      ((contrast_lower a (s+i) k d ap (by omega) hd integral).trans
        (contrast_le_observed a (s+i) k d ap (by omega)))
  have add := sum_le_sum (s:=range l) (fun i _ => cmp i)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_div] at add
  have tp : 0 < t := by unfold t; positivity
  have p := mul_le_mul_of_nonneg_left (total.trans calibration)
    (show 0 ≤ exp (-t*M)*t by positivity)
  have q := div_le_div_of_nonneg_right total (show 0 ≤ (2:ℝ)^k/d by positivity)
  change (l:ℝ)*exp (-t*M) - _ ≤ _
  unfold block
  linarith only [add,p,q]
  where
    sub_le_sub_left' {x y : ℝ} (h : x ≤ y) (z : ℝ) : x-z ≤ y-z := by linarith

theorem finite_lower (a s l k d c : ℕ) (M : ℝ)
    (ap : 0 < a) (past : 2^(8*a) ≤ s) (hs : k ≤ s) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) (calibration : Predictor251.span s l c ≤ l*M) :
    (l:ℝ)*exp (-(2/(a:ℝ))*M) - Predictor251.span s l c / ((2:ℝ)^k/d) ≤
      block a s l k d :=
  block_lower a s l k d M _ ap past hs hd integral (Predictor251.finite_mass _ _ _) calibration

def mean (j a : ℕ) :=
  block a (2^j) (2^j) (width j) (Boundary251.multiplier j) / (2:ℝ)^j

theorem band_lower (j a : ℕ) (hj : 8 ≤ j) (ap : 0 < a) (size : 8*a ≤ j)
    (integral : ∃ z : ℤ, (Boundary251.multiplier j:ℝ)*G 0=z) :
    exp (-(2/(a:ℝ))*(30*j))-15/(Boundary251.multiplier j:ℝ) ≤ mean j a := by
  have sum : (∑ i ∈ range (2^j), G (2^j+i)) ≤ (budget j:ℝ) := by
    simpa only [Nat.add_zero] using band_mass j 0 hj (Nat.zero_le _)
  have h := block_lower a (2^j) (2^j) (width j) (Boundary251.multiplier j)
    (30*j) (budget j) ap (pow_le_pow_right₀ (by decide) size)
    (by have := width_ok j hj;omega) (Boundary251.positive j) integral sum
    (by push_cast; linarith only [Boundary251.band_prime j hj])
  push_cast at h
  rw [mean,le_div_iff₀ (by positivity)]
  linarith only [h,Advantage251.fine_error j hj]

#print axioms Spectrum251.contrast_le_observed
#print axioms Spectrum251.block_lower
#print axioms Spectrum251.finite_lower
#print axioms Spectrum251.band_lower
end Spectrum251
