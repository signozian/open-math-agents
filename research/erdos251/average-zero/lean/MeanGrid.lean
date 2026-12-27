import FirstMultiplier

/-!
Sum over all the masks and the whole interval of positive multipliers.
The resulting upper bound no longer involves the multiplier horizon.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def clock (n D : ℕ) (A : Finset ℕ) :=
  (Icc 1 D).filter (fun i => Hit n i A)

def single (n i : ℕ) :=
  ∑ A ∈ (range n).powerset, if Hit n i A then weight (refSum n) A else 0

def average (n D : ℕ) :=
  (∑ i ∈ Icc 1 D, single n i) / D

def bill (n : ℕ) (A : Finset ℕ) :=
  weight (refSum n) A / first n A

theorem clock_bound (n D : ℕ) (A : Finset ℕ) :
    (clock n D A).card * first n A ≤ D := by
  apply packed
  · intro i hi
    obtain ⟨e,g⟩ := mem_filter.mp hi
    obtain ⟨a,b⟩ := mem_Icc.mp e
    exact ⟨first_hit a g,b⟩
  · exact fun i hi j hj e => first_sep e (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem total (n D : ℕ) :
    ∑ i ∈ Icc 1 D, single n i =
      ∑ A ∈ (range n).powerset, ((clock n D A).card:ℝ) * weight (refSum n) A := by
  unfold single
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem average_le {n D : ℕ} (d : 0 < D) (h : 0 < base (refSum n) n) :
    average n D ≤ ∑ A ∈ (range n).powerset, bill n A := by
  rw [average,total,sum_div]
  apply sum_le_sum
  intro A ha
  have p := (first_spec n A).1
  have a : ((clock n D A).card:ℝ)*first n A ≤ D := by
    exact_mod_cast clock_bound n D A
  rw [bill,div_le_div_iff₀ (by positivity) (by positivity)]
  have v := mul_le_mul_of_nonneg_right a (weight_pos h (mem_powerset.mp ha)).le
  linarith only [v]

end Average251
#print axioms Average251.clock_bound
#print axioms Average251.total
#print axioms Average251.average_le
