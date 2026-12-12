import Intensity
import BandLength

/-!
For the unchanged prime series, rationality would give an arbitrarily
large ratio of two means on every late dyadic band. The rule only reads
a short word of previous gaps and the distance since the last prime.
No prime number theorem or unproved distribution estimate is an input.
-/

noncomputable section
namespace Advantage251
open Finset Remote251 Response251 Intensity251 Real Filter
open Boundary251 (multiplier positive wide band_prime eventually_divides)

def slope (j : ℕ) (C : ℝ) : ℝ := 36*C/j
def margin (C : ℝ) := exp (-(2160*C))/2
def onPrimes (j : ℕ) (C : ℝ) :=
  primeMass (2^j) (2^j) (width j) (multiplier j) (slope j C) / (2:ℝ)^j
def onAll (j : ℕ) (C : ℝ) :=
  allMass (2^j) (2^j) (width j) (multiplier j) (slope j C) / BandLength251.length j

theorem rate_lower {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    t/2 ≤ rate t := by
  have a := add_one_le_exp t
  have b : exp (-t) ≤ 1/(t+1) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) a
  have c : t/2 ≤ 1-1/(t+1) := by
    field_simp
    nlinarith
  unfold rate
  linarith

theorem nonnegative (s l k d : ℕ) (t : ℝ) (ht : 0 < t) :
    0 ≤ allMass s l k d t := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (pulse_range ht _).1

theorem fine_error (j : ℕ) (hj : 8 ≤ j) :
    (budget j:ℝ)/((2:ℝ)^(width j)/multiplier j) ≤
      (2:ℝ)^j * (15/multiplier j) := by
  have d0 := positive j
  have w : 2*((j:ℝ)*(multiplier j:ℝ)^2) < (2:ℝ)^width j := by
    exact_mod_cast wide j
  have h := band_prime j hj
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ (multiplier j:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left w.le (show 0 ≤ 15*(2:ℝ)^j by positivity)]

theorem arbitrary_ratio (j : ℕ) (C : ℝ) (hj : 8 ≤ j) (hc : 0 < C)
    (late : 36*C ≤ j)
    (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    C * onAll j C + exp (-(2160*C)) - 15/multiplier j ≤ onPrimes j C := by
  let N := 2^j
  let D := BandLength251.length j
  let t := slope j C
  let M := allMass N N (width j) (multiplier j) t
  let P := primeMass N N (width j) (multiplier j) t
  have jp : (0:ℝ) < j := by positivity
  have np : (0:ℝ) < N := by unfold N; positivity
  have ht : 0 < t := by unfold t slope; positivity
  have htu : t ≤ 1 := (div_le_one jp).mpr late
  have hD : (N:ℝ)*j ≤ 18*D := BandLength251.lower_length j hj
  have dp : (0:ℝ) < D := by linarith only [hD,mul_pos np jp]
  have factor : C*(N:ℝ)/D ≤ rate t := by
    apply le_trans _ (rate_lower ht htu)
    unfold t slope
    field_simp
    linarith only [hD]
  have mult : C*(N:ℝ)/D * M ≤ rate t * M :=
    mul_le_mul_of_nonneg_right factor (nonnegative _ _ _ _ _ ht)
  have past : width j ≤ N := by
    have := width_ok j hj
    unfold N
    omega
  have mass : (∑ i ∈ range N, G (N+i)) ≤ (budget j:ℝ) := by
    simpa only [Nat.add_zero] using band_mass j 0 hj (Nat.zero_le _)
  have up : (budget j:ℝ) ≤ (N:ℝ)*(30*j) := by
    rw [show (N:ℝ) = 2^j by simp [N]]
    linarith only [band_prime j hj]
  have r := budget_lower N N (width j) (multiplier j) t (30*j) (budget j)
    past (positive j) ht integral mass up
  rw [show -(2*t)*(30*j) = -(2160*C) by unfold t slope; field_simp; ring] at r
  change _ ≤ P - rate t*M at r
  have er : (budget j:ℝ)/((2:ℝ)^(width j)/multiplier j) ≤
      (N:ℝ)*(15/multiplier j) := by
    rw [show (N:ℝ) = 2^j by simp [N]]
    exact fine_error j hj
  rw [onPrimes,show (2:ℝ)^j=(N:ℝ) by simp [N],le_div_iff₀ np]
  change (C*(M/D)+exp (-(2160*C))-15/(multiplier j:ℝ))*(N:ℝ) ≤ P
  rw [show C*(N:ℝ)/D*M=C*(M/D)*N by ring] at mult
  linarith only [mult,r,er]

theorem scheduled_integral (h : ¬ (type_of% @Erdos251.erdos_251)) :
    ∀ᶠ j in atTop, ∃ z : ℤ, (multiplier j:ℝ)*G 0=z := by
  have r : ¬ Irrational classicalTotal := by
    rw [classicalTotal_eq]
    change ¬ Irrational total at h
    exact fun irr => h (Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr))
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational r
  obtain ⟨s,hs⟩ := eventually_divides _ x.den_pos
  refine eventually_atTop.2 ⟨s,?_⟩
  intro j hj
  obtain ⟨v,hv⟩ := hs j hj
  refine ⟨(v:ℤ)*x.num-multiplier j*(p 0:ℤ),?_⟩
  rw [G,T,pow_zero,one_mul,pre,← classicalTotal_eq,hx,Rat.cast_def,hv]
  push_cast
  field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
  ring

theorem eventually_huge (u : ℝ) : ∀ᶠ j in atTop, u < (multiplier j:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max u 0)
  have mp : 0 < m := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hm
  obtain ⟨s,hs⟩ := eventually_divides _ mp
  refine eventually_atTop.2 ⟨s,fun j hj => ?_⟩
  exact lt_of_lt_of_le ((le_max_left u 0).trans_lt hm)
    (by exact_mod_cast Nat.le_of_dvd (positive j) (hs j hj))

theorem eventually_beats (h : ¬ (type_of% @Erdos251.erdos_251)) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ j in atTop, C * onAll j C + margin C < onPrimes j C := by
  obtain ⟨m,hm⟩ := exists_nat_gt (36*C)
  filter_upwards [eventually_ge_atTop (max 8 m),scheduled_integral h,
    eventually_huge (15/margin C)] with j hj integral big
  have late : 36*C ≤ j := hm.le.trans (by exact_mod_cast (show m ≤ j by omega))
  have small : 15/(multiplier j:ℝ) < margin C := by
    rw [div_lt_iff₀ (show (0:ℝ) < margin C by unfold margin; positivity)] at big
    rw [div_lt_iff₀ (show (0:ℝ) < multiplier j by exact_mod_cast positive j),mul_comm]
    exact big
  apply lt_of_lt_of_le _ (arbitrary_ratio j C (by omega) hc late integral)
  unfold margin at *
  linarith only [small]

theorem pinned (hw : ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∃ j ≥ s,
    onPrimes j C ≤ C * onAll j C + margin C) :
    type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨C,hc,w⟩ := hw
  obtain ⟨s,hs⟩ := eventually_atTop.mp (eventually_beats fail C hc)
  obtain ⟨j,hj,b⟩ := w s
  exact (not_lt_of_ge b) (hs j hj)

#print axioms Advantage251.arbitrary_ratio
#print axioms Advantage251.eventually_beats
#print axioms Advantage251.pinned

end Advantage251
