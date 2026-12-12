import SquareTest

/-!
A rational score up to an integer deadline. Its prime total minus a
multiple of its ordinary total counts exactly the missed deadlines
with a correction computable before observing each gap.
-/

noncomputable section
namespace Spectrum251
open Finset Remote251 Predictor251 Real

def ratio (a : ℕ) : ℝ := a/((a:ℝ)+1)
def rate (a : ℕ) : ℝ := 1/((a:ℝ)+1)
def deadline (e k d : ℕ) : ℕ := ⌊2*earlier e k d⌋₊

def pulse (a D h : ℕ) : ℝ :=
  if h ≤ D then ratio a ^ (D-h) else 0

def miss (D g : ℕ) : ℝ := if D < g then 1 else 0

def contrast (a D g : ℕ) :=
  pulse a D g - rate a * ∑ i ∈ range g, pulse a D (i+1)

theorem pulse_nonneg (a D h : ℕ) : 0 ≤ pulse a D h := by
  unfold pulse ratio
  split_ifs <;> positivity

theorem pulse_step (a D i : ℕ) :
    rate a*pulse a D (i+1) = ratio a ^ (D-(i+1)) - ratio a ^ (D-i) := by
  unfold pulse
  split_ifs with h
  · have eq : D-i = D-(i+1)+1 := by omega
    rw [eq,pow_succ]
    have norm : rate a + ratio a = 1 := by unfold rate ratio; field_simp; ring
    linear_combination (ratio a ^ (D-(i+1)))*norm
  · rw [Nat.sub_eq_zero_of_le (by omega : D ≤ i+1),
        Nat.sub_eq_zero_of_le (by omega : D ≤ i)]
    ring

theorem count_exact (a D g : ℕ) :
    contrast a D g = ratio a ^ D - miss D g := by
  unfold contrast
  rw [Finset.mul_sum]
  simp_rw [pulse_step]
  rw [sum_range_sub (fun i => ratio a ^ (D-i)),Nat.sub_zero]
  unfold pulse miss
  split_ifs with h h' h'
  · omega
  · ring
  · rw [Nat.sub_eq_zero_of_le h'.le,pow_zero]
    ring
  · omega

theorem ratio_low (a : ℕ) (ap : 0 < a) : exp (-(1/(a:ℝ))) ≤ ratio a := by
  rw [exp_neg,← one_div]
  have bound := one_div_le_one_div_of_le
    (show (0:ℝ) < 1/(a:ℝ)+1 by positivity) (add_one_le_exp (1/(a:ℝ)))
  apply bound.trans
  unfold ratio
  field_simp
  linarith

theorem cutoff_upper (e k d : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    (deadline e k d:ℝ) ≤ 2*G e := by
  have up : earlier e k d ≤ G e := by
    rcases lt_or_ge (G e) ((2:ℝ)^k/d) with lo|hi
    · exact (predicted e k d he hd integral lo).le
    · exact (Intensity251.earlier_le e k d hd).trans hi
  have pos : 0 ≤ earlier e k d := by
    unfold earlier Response251.back
    positivity
  exact (Nat.floor_le (mul_nonneg (by norm_num) pos)).trans
    (mul_le_mul_of_nonneg_left up (by norm_num))

theorem miss_le (e k d : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    miss (deadline e k d) (g e) ≤ G e / ((2:ℝ)^k/d) := by
  unfold miss
  split_ifs with bad
  · rw [one_le_div (by positivity)]
    by_contra! lo
    have eq := predicted e k d he hd integral lo
    have room : (g e:ℝ) ≤ 2*earlier e k d := by
      rw [eq]
      linarith only [G_pos (e+1),G_succ e]
    exact (not_lt_of_ge (Nat.le_floor room)) bad
  · exact div_nonneg (G_pos _).le (by positivity)

theorem contrast_lower (a e k d : ℕ) (ap : 0 < a) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    exp (-(2/(a:ℝ))*G e) - G e / ((2:ℝ)^k/d) ≤
      contrast a (deadline e k d) (g e) := by
  rw [count_exact]
  refine sub_le_sub ?_ (miss_le e k d he hd integral)
  have lower := pow_le_pow_left₀ (exp_pos _).le (ratio_low a ap) (deadline e k d)
  rw [← exp_nat_mul] at lower
  apply le_trans _ lower
  rw [exp_le_exp]
  have up := cutoff_upper e k d he hd integral
  field_simp
  linarith

#print axioms Spectrum251.count_exact
#print axioms Spectrum251.cutoff_upper
#print axioms Spectrum251.miss_le
#print axioms Spectrum251.contrast_lower
end Spectrum251
