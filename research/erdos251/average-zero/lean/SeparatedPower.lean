import FiniteCover

/-!
Global weight on any set of real centers separated by two to
the minus t, with every omission pattern permitted.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n t : ℕ} {F : Finset (Finset ℕ)} {C : Finset ℝ}

def pressure (t : ℕ) : ℝ := 2^27 * (t:ℝ)^3 * (4/3)^t

theorem payment (h : 8 ≤ t) :
    16*(4/3)^t + (3*(t:ℝ)+8)*roof t ≤ pressure t := by
  unfold roof pressure
  have v : (8:ℝ) ≤ t := by exact_mod_cast h
  have e := mul_le_mul_of_nonneg_right v (sq_nonneg (t:ℝ))
  have b : (1:ℝ) ≤ (t:ℝ)^2 := by nlinarith only [v]
  have w : 16 + (3*(t:ℝ)+8)*(2^20*(t:ℝ)^2) ≤ 2^27*(t:ℝ)^3 := by
    linarith only [e,b]
  linarith only [mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (4/3:ℝ)^t)]

theorem separated_power (h : 32 ≤ n) (u : 8 ≤ t)
    (sep : apart C (2^t)) (inside : Fits n F C) :
    (∑ A ∈ F, weight (refSum n) A) ≤ pressure t := by
  let R := F.filter fun A => ¬kept A n < t
  have s : Fits n R C := fun A ha => inside A (mem_filter.mp ha).1
  have p := prefix_pos h le_rfl
  have big : ∀ A ∈ R, ∃ i ∈ range (n+1), kept A i = t :=
    fun A ha => reaches A (le_of_not_gt (mem_filter.mp ha).2)
  have a := collect R (range (n+1)) (weight (refSum n))
    (fun A ha => (weight_pos p (s A ha).1).le) (fun i A => kept A i = t) big
  have v := a.trans ((sum_le_sum fun i hi =>
    one_row h (Nat.le_of_lt_succ (mem_range.mp hi)) u sep s).trans (roof_sum t _))
  rw [← sum_filter_add_sum_filter_not F (fun A => kept A n < t)]
  exact (add_le_add (unfinished h t inside) v).trans (payment u)

end Average251
#print axioms Average251.payment
#print axioms Average251.separated_power
