import IntegerPath

/-!
A terminal congruence for the folded half-positions produces a positive
integral height at every point of the row. Index 0 can be an extra anchor.
-/
namespace Bridge251
open Phase251.Model

def positions (y : ℕ → ℕ) (m : ℕ) := code (fun i => y (i+1)) m

theorem positive_lift (y : ℕ → ℕ) (m A : ℕ)
    (inc : ∀ i < m, y i < y (i+1)) (last : y m < A)
    (ok : 2^m ∣ A + positions y m) :
    ∃ H : ℕ → ℕ, H m = A - y m ∧ (∀ i ≤ m, 0 < H i ∧ H i ≤ A) ∧
      ∀ i < m, 2*H i = H (i+1) + 2*(y (i+1) - y i) := by
  obtain ⟨D,hd,stepD⟩ := extend_left (fun i => y (i+1)) m A ok
  have bound (i : ℕ) (hi : i ≤ m) : y i < D i ∧ D i ≤ A := by
    refine Nat.decreasingInduction' (P := fun j => y j < D j ∧ D j ≤ A) ?_ hi ?_
    · intro j hj _ next
      have edge := stepD j hj
      have grow := inc j hj
      omega
    · rw [hd]
      exact ⟨last,le_rfl⟩
  refine ⟨fun i => D i - y i,by simp only [hd],?_,?_⟩ <;> dsimp only
  · intro i hi
    have := bound i hi
    omega
  · intro i hi
    have := inc i hi
    have left := bound i hi.le
    have right := bound (i+1) hi
    have stepD' := stepD i hi
    omega

theorem from_lift (H y : ℕ → ℕ) (m : ℕ)
    (inc : ∀ i < m, y i < y (i+1))
    (ok : ∀ i < m, 2*H i = H (i+1) + 2*(y (i+1)-y i)) :
    2^m ∣ (H m + y m) + positions y m := by
  apply terminal_residue (fun i => H i + y i) (fun i => y (i+1))
  intro i hi
  have := inc i hi
  have stepH := ok i hi
  omega

end Bridge251
#print axioms Bridge251.positive_lift
#print axioms Bridge251.from_lift
