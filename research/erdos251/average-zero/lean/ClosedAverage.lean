import AnchorTail

/-!
No survey assumption occurs in this result. A single common
interval of 8192 labels is always retained, and all other first-half
positions can be omitted or kept independently.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def allowed (n i : ℕ) :=
  (range n).powerset.filter (fun A => fresh A i 8192)

def reservedAverage (n i D : ℕ) :=
  (∑ m ∈ Icc 1 D, ∑ A ∈ allowed n i,
    if Hit n m A then weight (refSum n) A else 0) / D

variable {i n D : ℕ}

theorem selected (n i k : ℕ) :
    (allowed n i).filter (fun A => rankBits n A = k) = restricted n i k := by
  ext A
  simp only [allowed,restricted,binSet,mem_filter]
  tauto

theorem reserved_reciprocal (s : Anchor i) (hn : 42000000000000000 ≤ n) :
    ∑ A ∈ allowed n i, bill n A < 1/2^1024 := by
  have z := reserved_total s hn ((allowed n i).image (rankBits n))
  unfold reservedDue at z
  simp only [← selected] at z
  rw [sum_fiberwise_of_maps_to (fun _ a => mem_image_of_mem (rankBits n) a)] at z
  exact z

theorem per_mask {A : Finset ℕ} (h : 32 ≤ n) (p : 0 < D) (a : A ⊆ range n) :
    (∑ m ∈ Icc 1 D, if Hit n m A then weight (refSum n) A else 0) / (D:ℝ)
      ≤ bill n A := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((clock n D A).card:ℝ) * weight (refSum n) A / D ≤ _
  have u := first_pos n A
  have z : ((clock n D A).card:ℝ)*first n A ≤ D := by
    exact_mod_cast clock_bound n D A
  rw [bill,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right z (weight_pos (prefix_pos h le_rfl) a).le]

theorem reserved_upper (s : Anchor i) (hn : 42000000000000000 ≤ n) (p : 0 < D) :
    reservedAverage n i D < 1/2^1024 := by
  rw [reservedAverage,sum_comm,sum_div]
  apply lt_of_le_of_lt _ (reserved_reciprocal s hn)
  exact sum_le_sum fun A ha =>
    per_mask (by omega) p (mem_powerset.mp (mem_filter.mp ha).1)

theorem closed_average :
    ∃ i : ℕ, 16000000000000000 ≤ i ∧ i ≤ 41125901746842624 ∧
      ∀ n : ℕ, 42000000000000000 ≤ n → ∀ D : ℕ, 0 < D →
        reservedAverage n i D < 1/2^1024 := by
  obtain ⟨i,s⟩ := anchor_exists
  exact ⟨i,s.1.rank.1,s.1.rank.2,fun _ h _ p => reserved_upper s h p⟩

end Average251
#print axioms Average251.reserved_reciprocal
#print axioms Average251.per_mask
#print axioms Average251.reserved_upper
#print axioms Average251.closed_average
