import Mathlib.Tactic

/-!
Deleting one entry can interrupt at most r length-r continuations.
The argument allows arbitrary clustering of the deletions.
-/
namespace Thin251
open Finset
variable {f : ℕ → ℕ}

def missed (f : ℕ → ℕ) (i : ℕ) := f i - i

theorem missed_mono (inc : StrictMono f) : Monotone (missed f) := by
  apply monotone_nat_of_le_succ
  intro i
  have h : f i < f (i+1) := inc (Nat.lt_succ_self i)
  unfold missed
  omega

theorem intact (inc : StrictMono f) {i r : ℕ}
    (clean : missed f (i+r) = missed f i) (j : ℕ) (hj : j ≤ r) :
    f (i+j) = f i+j := by
  have m := missed_mono inc
  have e : missed f (i+j) = missed f i :=
    le_antisymm ((m (by omega : i+j ≤ i+r)).trans_eq clean) (m (by omega))
  have x : i ≤ f i := inc.id_le i
  have y : i+j ≤ f (i+j) := inc.id_le (i+j)
  unfold missed at e
  omega

def interrupted (f : ℕ → ℕ) (N r : ℕ) :=
  (range N).filter (fun i => missed f (i+r) ≠ missed f i)

theorem interruption_bound (inc : StrictMono f) (N r : ℕ) :
    (interrupted f N r).card ≤ r * missed f (N+r) := by
  let c := missed f
  have high (i : ℕ) : c i ≤ c (i+r) := missed_mono inc (by omega)
  have add : (∑ i ∈ range N, c i) + (∑ i ∈ range r, c (N+i)) =
      (∑ i ∈ range r, c i) + (∑ i ∈ range N, c (i+r)) := by
    rw [← sum_range_add,Nat.add_comm N r,sum_range_add]
    simp only [Nat.add_comm r]
  have count : (interrupted f N r).card =
      ∑ i ∈ range N, if c (i+r) ≠ c i then 1 else 0 := by
    rw [← sum_filter]
    simp [interrupted,c]
  have cost : (∑ i ∈ range N, c i) + (interrupted f N r).card ≤
      (∑ i ∈ range N, c (i+r)) := by
    rw [count,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := high i
    split <;> omega
  have stop : (∑ i ∈ range r, c (N+i)) ≤ r * c (N+r) := by
    have u (i : ℕ) (hi : i ∈ range r) : c (N+i) ≤ c (N+r) :=
      missed_mono inc (Nat.add_le_add_left (mem_range.mp hi).le _)
    simpa using sum_le_sum u
  change (interrupted f N r).card ≤ r * c (N+r)
  omega

end Thin251
#print axioms Thin251.intact
#print axioms Thin251.interruption_bound
