import CollapseOrder

/-!
After the last power of two in a rational denominator is removed,
doubling and subtracting an integer preserve the reduced denominator.
-/
noncomputable section
namespace Info251
open Remote251 Erase251

variable {i D h : ℕ}

theorem Reduced.step (r : Reduced D (T i)) (odd : Nat.Coprime 2 D) :
    Reduced D (T (i+1)) := by
  obtain ⟨pos,z,eq,cp⟩ := r
  refine ⟨pos,2*z-D*(p i:ℤ),?_,?_⟩
  · rw [orig]
    push_cast
    rw [← eq]
    ring
  · rw [IsCoprime.sub_mul_left_right_iff,IsCoprime.mul_right_iff]
    exact ⟨by exact_mod_cast odd.symm.isCoprime,cp⟩

theorem Reduced.later (r : Reduced D (T i)) (odd : Nat.Coprime 2 D)
    {j : ℕ} (le : i ≤ j) : Reduced D (T j) := by
  induction j, le using Nat.le_induction with
  | base => exact r
  | succ _ _ ih => exact ih.step odd

theorem integer_extension (r : Reduced D (T i)) (odd : Nat.Coprime 2 D)
    {j : ℕ} (le : i ≤ j) :
    (∃ x : ℤ, joined j h x = classicalTotal) ↔ (D:ℤ) ∣ 2^h-1 := by
  rw [← collapse_integer (r.later odd (le.trans (Nat.le_succ j)))]
  exact exists_congr fun x => (joined_iff j h x).trans eq_comm

theorem gap_extension (r : Reduced D (T i)) (odd : Nat.Coprime 2 D)
    {j : ℕ} (le : i ≤ j) (late : 0 < j) (pos : 0 < h)
    (gap : ∑ k ∈ Finset.range h, G (j+1+k) < g (j-1)) :
    (∃ x : ℤ, (p (j-1):ℤ) < x ∧ x < p j ∧ joined j h x = classicalTotal) ↔
        (D:ℤ) ∣ 2^h-1 := by
  rw [← integer_extension r odd le]
  constructor
  · rintro ⟨x,_,_,e⟩
    exact ⟨x,e⟩
  · rintro ⟨x,e⟩
    have place := collapse_in_gap j h pos gap late
    rw [← (joined_iff j h x).mp e] at place
    exact ⟨x,by exact_mod_cast place.1,by exact_mod_cast place.2,e⟩

end Info251
#print axioms Info251.Reduced.later
#print axioms Info251.integer_extension
#print axioms Info251.gap_extension
