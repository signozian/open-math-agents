import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
The obstruction to a root of the denominator is a finite recurrence
for the coefficients of a quotient polynomial. The strict exterior
case is an energy identity and the unit circle case is a backward
recursion.
-/
noncomputable section
namespace Hankel251
open Finset
open scoped ComplexConjugate

theorem difference (a u v : ℂ) :
    ‖a*u+v‖^2 - ‖u+conj a*v‖^2 = (‖a‖^2-1)*(‖u‖^2-‖v‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem telescope (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range n, (f (i+1)-f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem energy (n : ℕ) (a : ℂ) (u v : ℕ → ℂ) (hu : u n = 0) (hv : v n = 0)
    (step : ∀ i < n, a*u i + v i = u (i+1) + conj a*v (i+1)) :
    (‖a‖^2-1)*((∑ i ∈ range n, ‖u i‖^2)-(∑ i ∈ range n, ‖v i‖^2)) =
       -‖u 0+conj a*v 0‖^2 := by
  let f (i : ℕ) := ‖u i+conj a*v i‖^2
  have one (i : ℕ) (hi : i ∈ range n) :
      (‖a‖^2-1)*(‖u i‖^2-‖v i‖^2) = f (i+1)-f i := by
    rw [← difference,step i (mem_range.mp hi)]
  rw [← sum_sub_distrib,mul_sum, sum_congr rfl one,telescope]
  simp [f,hu,hv]

theorem circle (n : ℕ) (a : ℂ) (u v : ℕ → ℂ) (hu : u n = 0) (hv : v n = 0)
    (ha : ‖a‖ = 1) (step : ∀ i < n, a*u i + v i = u (i+1) + conj a*v (i+1)) :
    ∀ i ≤ n, a*u i + v i = 0 := by
  have aa : conj a * a = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    norm_num
  have all (k : ℕ) : a*u (n-k) + v (n-k) = 0 := by
    induction k with
    | zero => simp [hu,hv]
    | succ k ih =>
      by_cases h : k < n
      · rw [step _ (by omega : n-(k+1)<n),show n-(k+1)+1=n-k by omega]
        have v := congrArg (fun z : ℂ => conj a * z) ih
        simpa [mul_add,← mul_assoc,aa] using v
      · rwa [show n-(k+1)=n-k by omega]
  intro i hi
  simpa [Nat.sub_sub_self hi] using all (n-i)

theorem no_factor (n : ℕ) (a : ℂ) (u v : ℕ → ℂ) (hu : u n = 0) (hv : v n = 0)
    (ha : 1 ≤ ‖a‖) (step : ∀ i < n, a*u i + v i = u (i+1) + conj a*v (i+1))
    (strict : ∑ i ∈ range n, ‖v i‖^2 < ∑ i ∈ range n, ‖u i‖^2) : False := by
  rcases ha.eq_or_lt with h | h
  · have eq := circle n a u v hu hv h.symm step
    have same : ∑ i ∈ range n, ‖v i‖^2 = ∑ i ∈ range n, ‖u i‖^2 := by
      apply sum_congr rfl
      intro i hi
      have vi : v i = -(a*u i) := eq_neg_of_add_eq_zero_left
        (by rw [add_comm]; exact eq i (mem_range.mp hi).le)
      rw [vi,norm_neg,norm_mul,← h,one_mul]
    exact strict.ne same
  · have pos := mul_pos (show 0 < ‖a‖^2-1 by nlinarith) (sub_pos.mpr strict)
    rw [energy n a u v hu hv step] at pos
    exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) pos

end Hankel251

#print axioms Hankel251.difference
#print axioms Hankel251.energy
#print axioms Hankel251.circle
#print axioms Hankel251.no_factor
