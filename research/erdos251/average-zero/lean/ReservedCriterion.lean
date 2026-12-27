import ClosedAverage

/-!
A fixed protected interval does not alter the equivalence to the
original question. For the empty mask we obtain a stronger bound
with 1120 binary places, uniformly over every later input length.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Filter

def ReservedZero (i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∀ D : ℕ, 0 < D → reservedAverage n i D < ε

variable {n i D : ℕ}

theorem reserved_le (h : 32 ≤ n) (i D : ℕ) :
    reservedAverage n i D ≤ average n D := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro m _
  unfold single
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro A a _
  split
  · exact (weight_pos (prefix_pos h le_rfl) (mem_powerset.mp a)).le
  · exact le_rfl

theorem empty_cost (hn : 32 ≤ n) (i : ℕ) (p : 0 < D) (hit : Hit n D ∅) :
    1/(D:ℝ) ≤ reservedAverage n i D := by
  let f := fun m (A : Finset ℕ) => if Hit n m A then weight (refSum n) A else 0
  have pos : ∀ m, ∀ A ∈ allowed n i, 0 ≤ f m A := by
    intro m A ha
    unfold f
    split
    · exact (weight_pos (prefix_pos hn le_rfl) (mem_powerset.mp (mem_filter.mp ha).1)).le
    · exact le_refl _
  have a : ∅ ∈ allowed n i := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ _ _ => notMem_empty _⟩
  have z : f D ∅ = 1 := by simp [f,hit,weight]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← z]
  exact (single_le_sum (pos D) a).trans (single_le_sum (s:=Icc 1 D)
    (f:=fun m => ∑ A ∈ allowed n i, f m A)
    (fun m _ => sum_nonneg (pos m)) (mem_Icc.mpr ⟨p,le_rfl⟩))

theorem reserved_iff (i : ℕ) : Irrational classicalTotal ↔ ReservedZero i := by
  constructor
  · intro h ε p N
    obtain ⟨n,l,w⟩ := uniform_of_irrational h ε p (max N 32)
    exact ⟨n,by omega,fun D d => (reserved_le (by omega : 32 ≤ n) i D).trans_lt (w D d)⟩
  · intro test
    by_contra rat
    obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
    have p := q.den_pos
    obtain ⟨N,v⟩ := eventually_atTop.mp (eventual_height p)
    obtain ⟨n,u,t⟩ := test (1/q.den) (by positivity) (max 32 N)
    have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
      rw [eq,Rat.cast_def]
      field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
    have a := (v n (by omega)).2.1
    have l : 8*q.den*cap n ≤ 2^n :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16))).trans a
    exact (t q.den p).not_ge (empty_cost (by omega) i p (forced_empty grid l))

theorem pinned_reserved_iff (i : ℕ) : (type_of% @Erdos251.erdos_251) ↔ ReservedZero i :=
  pinned_average_iff.trans (uniform_iff.symm.trans (reserved_iff i))

set_option exponentiation.threshold 4096 in
theorem closed_unedited (hn : 42000000000000000 ≤ n) (D : ℕ) :
    (clock n D ∅).card * (2^1120+1) ≤ D := by
  obtain ⟨i,s⟩ := anchor_exists
  have e : 2^1120 < first n ∅ := by
    by_contra! b
    have c := anchor_denominator s hn (by decide : 1120 ≤ 2048) b
      (by simp [paid]) (fun _ _ _ => notMem_empty _)
    exact c.not_ge ((core_le _ _).trans b)
  exact (Nat.mul_le_mul_left _ e).trans (clock_bound n D ∅)

end Average251
#print axioms Average251.empty_cost
#print axioms Average251.reserved_iff
#print axioms Average251.pinned_reserved_iff
#print axioms Average251.closed_unedited
