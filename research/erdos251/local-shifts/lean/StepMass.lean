import TailRanges

/-!
The sum of all e-step increases on a dyadic interval is bounded
by e times the terminal height. This yields a finite exceptional
count for displacements exceeding a local average spacing.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Erase251

def stepSize (a e i : ℕ) := T (a+1+i+e)-T (a+1+i)

theorem total_step {a e : ℕ} (b : e ≤ a) :
    ∑ i ∈ range a, stepSize a e i ≤ (e:ℝ)*T (3*a) := by
  induction e with
  | zero => simp [stepSize]
  | succ e ih =>
    have s : ∑ i ∈ range a, stepSize a (e+1) i =
        ∑ i ∈ range a, stepSize a e i +
          ∑ i ∈ range a, (T (a+1+e+(i+1))-T (a+1+e+i)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold stepSize
      rw [show a+1+e+(i+1)=a+1+i+(e+1) by omega,show a+1+e+i=a+1+i+e by omega]
      ring
    have t := sum_range_sub (fun i => T (a+1+e+i)) a
    rw [s,t]
    push_cast
    linarith only [ih (by omega),growing.monotone (show a+1+e+a ≤ 3*a by omega),
      (tail_height (a+1+e+0)).1]

theorem excess_card {a e K : ℕ} (b : e ≤ a) (h : T (3*a) ≤ (p (4*a):ℝ)+1)
    {F : Finset ℕ} (sub : F ⊆ range a)
    (large : ∀ i ∈ F, (K:ℝ)*sizePerRank (a+1+i) ≤ stepSize a e i) :
    F.card*K ≤ 2*a*e := by
  let q := (p (4*a):ℝ)+1
  have low : ∑ _i ∈ F, (K:ℝ)*q ≤ ∑ i ∈ F, (2*(a:ℝ))*stepSize a e i := by
    apply sum_le_sum
    intro i hi
    have l := mem_range.mp (sub hi)
    have u := size_compare (a:=a) (r:=a+1+i) (by omega) (by omega)
    have t : q ≤ 2*(a:ℝ)*sizePerRank (a+1+i) := by
      unfold q
      exact_mod_cast u
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_left (large i hi) (by positivity : (0:ℝ) ≤ 2*a)]
  have up : ∑ i ∈ F, stepSize a e i ≤ (e:ℝ)*q := by
    apply le_trans _ ((total_step b).trans (mul_le_mul_of_nonneg_left h (by positivity)))
    apply sum_le_sum_of_subset_of_nonneg sub
    exact fun i _ _ => sub_nonneg.mpr (growing.monotone (by omega))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at low
  have cmp : (F.card:ℝ)*K ≤ 2*a*e := by
    apply le_of_mul_le_mul_right _ (by unfold q; positivity : (0:ℝ)<q)
    linarith only [low,mul_le_mul_of_nonneg_left up (by positivity : (0:ℝ) ≤ 2*a)]
  exact_mod_cast cmp

end LocalShift251
#print axioms LocalShift251.total_step
#print axioms LocalShift251.excess_card
