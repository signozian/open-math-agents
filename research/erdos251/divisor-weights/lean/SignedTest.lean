import Columns

/-!
A finite comparison with a signed measure. This applies when independent
columns are obtained from mutually exclusive residues by a signed kernel.
-/
noncomputable section
namespace Divisor251
open Finset

variable {ι Ω R A B : Type*} [Fintype ι] [Fintype Ω] [Fintype R]
variable [DecidableEq ι] [Fintype A] [Fintype B]

def mix (p : A → ℝ) (M : A → B → ℝ) (y : B) : ℝ := ∑ x, p x * M x y

theorem mix_integral (p : A → ℝ) (M : A → B → ℝ) (g : B → ℝ) :
    ∑ y, mix p M y * g y = ∑ x, p x * ∑ y, M x y * g y := by
  simp only [mix, Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem mix_variation (p : A → ℝ) (M : A → B → ℝ) {v : ℝ}
    (hv : ∀ x, ∑ y, |M x y| ≤ v) :
    ∑ y, |mix p M y| ≤ (∑ x, |p x|) * v := by
  refine (Finset.sum_le_sum (fun y _ => abs_sum_le_sum_abs (fun x => p x * M x y) _)).trans ?_
  rw [Finset.sum_comm,Finset.sum_mul]
  simp only [abs_mul, ← Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)

theorem signed_column_test (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {b : ℝ} (hb : 0 ≤ b) (total : ∀ r, ∑ i, cost r i ≤ b)
    (parts : ∀ r i, Growth (localSum (v r i) (H i)) (cost r i))
    (bound : ∀ i y t, ‖H i y ((t : ℝ) * Complex.I)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (transform w H s).re ≤ (∑ x, |w x|) * Real.exp (b*s) := by
  apply (Complex.re_le_norm _).trans
  exact (transform_growth w H c v cost hw hb total parts).half_plane
    (transform_norm w H bound) (z := s) hs

theorem signed_estimate (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {b : ℝ} (hb : 0 ≤ b) (total : ∀ r, ∑ i, cost r i ≤ b)
    (parts : ∀ r i, Growth (localSum (v r i) (H i)) (cost r i))
    (bound : ∀ i y t, ‖H i y ((t : ℝ) * Complex.I)‖ ≤ 1) {s : ℝ} (hs : 0 < s)
    (mass : ∑ x, w x = 1) (g : (ι → Ω) → ℝ) {E : ℝ}
    (lower : ∀ x, w x * (1 + s*g x) - |w x| * E ≤
      w x * (∏ i, H i (x i) s).re) :
    ∑ x, w x * g x ≤ ((∑ x, |w x|)*(Real.exp (b*s)+E)-1)/s := by
  have up := signed_column_test w H c v cost hw hb total parts bound hs.le
  simp only [transform, Complex.re_sum, Complex.re_ofReal_mul] at up
  have h := (Finset.sum_le_sum fun x _ => lower x).trans up
  simp only [mul_add,mul_one,← mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,mass] at h
  have t : ∑ x, w x * s * g x = (∑ x, w x * g x)*s := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [t] at h
  rw [le_div_iff₀ hs]
  linarith

end Divisor251

#print axioms Divisor251.mix_integral
#print axioms Divisor251.mix_variation
#print axioms Divisor251.signed_column_test
#print axioms Divisor251.signed_estimate
