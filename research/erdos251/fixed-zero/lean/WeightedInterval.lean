import WeightTree

/-!
An interval of length 2^(-n-2) captures total omission weight
at most one. The last n inputs are all retained. The first n
may be omitted in any pattern, including the empty and full masks.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Finset

def refSum (n : ℕ) := truncated ∅ (2*n)

variable {A : Finset ℕ} {n : ℕ}

theorem same_suffix (h : A ⊆ range n) :
    walk A (truncated A (2*n)) n = walk ∅ (refSum n) n := by
  have eq (i : ℕ) (hi : i ≤ 2*n) (le : n ≤ i) :
      walk A (truncated A (2*n)) i = walk ∅ (refSum n) i := by
    induction hi using Nat.decreasingInduction with
    | self => rw [refSum,at_end,at_end]
    | of_succ j _ ih =>
      have k := ih (by omega)
      have no : j ∉ A := fun e => (mem_range.mp (h e)).not_ge le
      simp only [walk,no,notMem_empty,if_false] at k
      linarith only [k]
  exact eq n (by omega) le_rfl

theorem terminal_offset (h : A ⊆ range n) (t : ℝ) :
    offset A (refSum n) t n = 2^(kept A n)*(t-truncated A (2*n)) := by
  rw [offset,← same_suffix h,expand_walk,expand_walk]
  ring

theorem terminal_gauge {t : ℝ} (h : A ⊆ range n)
    (endhigh : 1/4 ≤ base (refSum n) n)
    (a : truncated A (2*n) ≤ t) (b : t-truncated A (2*n) ≤ radius n/4) :
    gauge (base (refSum n) n) (offset A (refSum n) t n) = 1 := by
  rw [terminal_offset h]
  apply gauge_unit (by linarith only [endhigh]) (mul_nonneg (by positivity) (sub_nonneg.mpr a))
  apply le_trans _ endhigh
  have c := b.trans (div_le_div_of_nonneg_right (radius_anti (kept_small A n)) (by norm_num))
  rw [radius,div_right_comm] at c
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp c

theorem interval_mass (endhigh : 1/4 ≤ base (refSum n) n) (t : ℝ) :
    (∑ A ∈ (range n).powerset with
      truncated A (2*n) ≤ t ∧ t-truncated A (2*n) ≤ radius n/4,
      weight (refSum n) A) ≤ 1 := by
  have h : 0 < base (refSum n) n := by linarith only [endhigh]
  have r := (weighted_tree h t).trans (gauge_le (base_pos h (Nat.zero_le _)) _)
  rw [sum_filter]
  apply le_trans _ r
  apply sum_le_sum
  intro A ha
  have sub := mem_powerset.mp ha
  split
  · next p => rw [terminal_gauge sub endhigh p.1 p.2,mul_one]
  · exact mul_nonneg (weight_pos h sub).le (gauge_pos h _)

end Zero251
#print axioms Zero251.same_suffix
#print axioms Zero251.terminal_gauge
#print axioms Zero251.interval_mass
