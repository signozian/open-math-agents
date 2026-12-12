import Predictor

/-!
A score computed before primality is observed. Its finite inequality
compares the total at subsequent primes to the total at all integers,
with an arbitrary exponential parameter and an explicit short-word error.
The imported modules are from the window-sieve study in the same repository.
-/

noncomputable section
namespace Intensity251
open Finset Remote251 Response251 Predictor251 Real

def kernel (t x : ℝ) : ℝ := exp (-t * max x 0)
def rate (t : ℝ) := 1 - exp (-t)
def pulse (t x : ℝ) := (kernel t x - kernel t (x+1))/rate t
def score (e k d : ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  pulse t (2*earlier e k d-h)

def primeMass (s l k d : ℕ) (t : ℝ) :=
  ∑ i ∈ range l, score (s+i) k d t (g (s+i))

def allMass (s l k d : ℕ) (t : ℝ) :=
  ∑ i ∈ range l, ∑ h ∈ range (g (s+i)), score (s+i) k d t (h+1)

def contrast (s l k d : ℕ) (t : ℝ) :=
  primeMass s l k d t - rate t * allMass s l k d t

theorem rate_pos {t : ℝ} (ht : 0 < t) : 0 < rate t := by
  unfold rate
  rw [sub_pos,← exp_zero,exp_lt_exp]
  linarith

theorem kernel_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < kernel t x ∧ kernel t x ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (le_max_right _ _))⟩

theorem decay {t : ℝ} (ht : 0 < t) {x y : ℝ} (h : x ≤ y) :
    kernel t y ≤ kernel t x :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (max_le_max_left' h) (by linarith))
  where
    max_le_max_left' {u v : ℝ} (hu : u ≤ v) : max u 0 ≤ max v 0 :=
      max_le_max hu le_rfl

theorem pulse_high {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    pulse t x = kernel t x := by
  rw [pulse,div_eq_iff (rate_pos ht).ne',rate,kernel,kernel,max_eq_left hx,
    max_eq_left (show 0 ≤ x+1 by linarith),mul_add,mul_one,exp_add]
  ring

theorem pulse_range {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ pulse t x ∧ pulse t x ≤ 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (decay ht (by linarith))) (rate_pos ht).le
  · rcases le_total 0 x with hx|hx
    · rw [pulse_high ht hx]
      exact (kernel_bounds ht x).2
    · rw [pulse,div_le_iff₀ (rate_pos ht),one_mul,rate]
      have h := decay ht (show x+1 ≤ 1 by linarith)
      rw [show kernel t 1 = exp (-t) by simp [kernel]] at h
      linarith only [h,(kernel_bounds ht x).2]

theorem full_gap (t u : ℝ) (ht : 0 < t) (l : ℕ) :
    rate t * (∑ h ∈ range l, pulse t (u-((h:ℝ)+1))) =
      kernel t (u-l) - kernel t u := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,mul_add,ih,pulse,mul_div_cancel₀ _ (rate_pos ht).ne',
        Nat.cast_succ,show u-((l:ℝ)+1)+1=u-l by ring]
    ring

theorem step (e k d : ℕ) (t : ℝ) (ht : 0 < t) :
    score e k d t (g e) - rate t * (∑ h ∈ range (g e), score e k d t (h+1)) =
      kernel t (2 * earlier e k d) + (score e k d t (g e) -
        kernel t (2 * earlier e k d - g e)) := by
  unfold score
  simp only [Nat.cast_succ]
  rw [full_gap t _ ht]
  ring

theorem earlier_le (e k d : ℕ) (hd : 0 < d) :
    earlier e k d ≤ (2:ℝ)^k/d := by
  unfold earlier back
  rw [Nat.cast_one,mul_one]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show residue (e-k) k d ≤ 2^k from Nat.sub_le _ _)) (by positivity)

theorem one_gap (e k d : ℕ) (t : ℝ) (ht : 0 < t) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    exp (-(2*t)*G e) - G e / ((2:ℝ)^k/d) ≤
      score e k d t (g e) - rate t * (∑ h ∈ range (g e), score e k d t (h+1)) := by
  rw [step e k d t ht]
  have id : exp (-(2*t)*G e) = kernel t (2*G e) := by
    rw [kernel,max_eq_left (by linarith [G_pos e])]
    congr 1
    ring
  rw [id]
  by_cases small : G e < (2:ℝ)^k/d
  · unfold score
    rw [predicted e k d he hd integral small,← G_succ,pulse_high ht (G_pos _).le]
    exact (sub_le_self _ (div_nonneg (G_pos e).le (by positivity))).trans (by simp)
  · have one : 1 ≤ G e / ((2:ℝ)^k/d) := (one_le_div (by positivity)).mpr (not_lt.mp small)
    have h := (earlier_le e k d hd).trans (not_lt.mp small)
    have bound := decay ht (show 2*earlier e k d ≤ 2*G e by linarith)
    unfold score
    linarith only [one,bound,(kernel_bounds ht (2*earlier e k d-g e)).2,
      (pulse_range ht (2*earlier e k d-g e)).1]

theorem tangent (t a x : ℝ) :
    exp (-t*a) * ((t*a+1) - t*x) ≤ exp (-t*x) := by
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (t*a-t*x)) (exp_pos (-t*a)).le
  rw [← exp_add, show -t*a+(t*a-t*x) = -t*x by ring] at b
  linarith only [b]

theorem budget_lower (s l k d : ℕ) (t a B : ℝ) (hs : k ≤ s) (hd : 0 < d)
    (ht : 0 < t) (integral : ∃ z : ℤ, (d:ℝ)*G 0=z)
    (mass : (∑ i ∈ range l, G (s+i)) ≤ B) (calibration : B ≤ l*a) :
    (l:ℝ)*exp (-(2*t)*a) - B / ((2:ℝ)^k/d) ≤ contrast s l k d t := by
  let V := ∑ i ∈ range l, G (s+i)
  have hc : V ≤ B := mass
  have ha := mul_le_mul_of_nonneg_left (hc.trans calibration)
    (show (0:ℝ) ≤ exp (-(2*t)*a)*(2*t) by positivity)
  have h (i : ℕ) :
      exp (-(2*t)*a)*((2*t*a+1)-2*t*G (s+i)) - G (s+i) / ((2:ℝ)^k/d) ≤
        score (s+i) k d t (g (s+i)) -
          rate t * (∑ j ∈ range (g (s+i)), score (s+i) k d t (j+1)) :=
    (sub_le_sub_left' (tangent _ _ _) _).trans
      (one_gap (s+i) k d t ht (by omega) hd integral)
  have b := sum_le_sum (s := range l) fun i _ => h i
  rw [sum_sub_distrib,← Finset.mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_div,sum_sub_distrib,← Finset.mul_sum] at b
  have small := div_le_div_of_nonneg_right hc (show 0 ≤ (2:ℝ)^k/d by positivity)
  unfold contrast primeMass allMass
  unfold V at ha small
  linarith only [b,small,ha]
  where
    sub_le_sub_left' {x y : ℝ} (h : x ≤ y) (z : ℝ) : x-z ≤ y-z := by linarith

theorem finite_lower (s l k d c : ℕ) (t a : ℝ) (hs : k ≤ s) (hd : 0 < d)
    (ht : 0 < t) (integral : ∃ z : ℤ, (d:ℝ)*G 0=z)
    (calibration : span s l c ≤ l*a) :
    (l:ℝ)*exp (-(2*t)*a) - span s l c / ((2:ℝ)^k/d) ≤ contrast s l k d t :=
  budget_lower s l k d t a (span s l c) hs hd ht integral (finite_mass s l c) calibration

def Weak : Prop := ∀ d : ℕ, 0<d →
  ∃ (s l k c : ℕ) (t a : ℝ), k ≤ s ∧ 0 < t ∧ span s l c ≤ l*a ∧
    contrast s l k d t < (l:ℝ)*exp (-(2*t)*a) - span s l c / ((2:ℝ)^k/d)

theorem pinned (hw : Weak) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    have r : ∃ z : ℤ, (x.den:ℝ)*G 0=z := by
      refine ⟨x.num - x.den*(p 0:ℤ),?_⟩
      rw [G,T,pow_zero,one_mul,pre,← classicalTotal_eq,hx,Rat.cast_def]
      push_cast
      field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
      ring
    obtain ⟨s,l,k,c,t,a,hs,ht,budget,witness⟩ := hw _ x.den_pos
    exact (not_lt_of_ge (finite_lower s l k x.den c t a hs x.den_pos ht r budget)) witness
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

#print axioms Intensity251.pulse_range
#print axioms Intensity251.step
#print axioms Intensity251.finite_lower
#print axioms Intensity251.pinned

end Intensity251
