import ResidueWidth

/-!
A decidable, finite test at each rank. The height and precision
may be any positive integer functions satisfying the given growth
conditions. The last instance uses explicit linear bounds.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

theorem pinned_grid {H R : ℕ → ℕ} (h : Monotone H) (g : Grows H)
    (p : ∀ i, 0 < R i) :
    (type_of% @Erdos251.erdos_251) ↔ ∀ m : ℕ, ∃ n, m ≤ n ∧
      Grid n (H n) (H (n+5)) (R n) (length n (H (n+5)) (R n)) := by
  simp_rw [grid_iff]
  exact pinned_finite h g p

def check (n : ℕ) : Bool :=
  decide (Grid n (n+1) (n+6) (n+1) (length n (n+6) (n+1)))

theorem pinned_decision : (type_of% @Erdos251.erdos_251) ↔
    ∀ m : ℕ, ∃ n, m ≤ n ∧ check n = true := by
  simp only [check,decide_eq_true_eq,grid_iff]
  exact linear_test

end Parity251
#print axioms Parity251.pinned_grid
#print axioms Parity251.pinned_decision
