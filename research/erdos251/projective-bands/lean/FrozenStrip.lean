import FiniteStrip

/-!
Consecutive failure on a sufficiently long strip has an
explicit consequence for all interior indices. The rational
witnesses are forced to coincide, however they were selected.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n j i : ℕ} {f : ℕ → Point}

theorem Strip.equal_step (h : Strip f n j) (l : n+1 ≤ i) (r : i+2 ≤ j)
    (b : budget n < 2^(j-n)) : (f i).value = (f (i+1)).value := by
  induction i,l using Nat.le_induction with
  | base =>
    exact (h.weak (by omega) (by omega)).antisymm (le_of_not_gt
      (fun s => b.not_ge (h.reach (by omega) s)))
  | succ i hi ih =>
    have v := ih (by omega)
    exact (h.weak (by omega) (by omega)).antisymm (le_of_not_gt
      (fun s => ((h.around (by omega : n ≤ i) r s).1).ne v))

theorem Strip.frozen (h : Strip f n j) (l : n+1 ≤ i) (r : i < j)
    (b : budget n < 2^(j-n)) : (f i).value = (f (n+1)).value := by
  induction i,l using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (h.equal_step hi r b).symm.trans (ih (by omega))

theorem frozen_window (h : 1000000000000 ≤ n) (l : n+2 < j)
    (b : budget n < 2^(j-n)) (v : ∀ i, n ≤ i → i ≤ j → ¬observed i) :
    ∃ y : ℝ, ∀ i, n < i → i < j → ∃ c : Point, c.tracks i ∧ c.value = y := by
  have candidate (k : ℕ) : ∃ c : Point, c.tracks (min j (max n k)) :=
    failure_point (v _ (by omega) (by omega))
  choose g a using candidate
  have t : Strip g n j := by
    refine ⟨h,fun i z w => ?_⟩
    simpa only [max_eq_right z,min_eq_right w] using a i
  exact ⟨(g (n+1)).value,fun i x y => ⟨_,t.ok _ x.le y.le,t.frozen x y b⟩⟩

end Projective251
#print axioms Projective251.Strip.equal_step
#print axioms Projective251.Strip.frozen
#print axioms Projective251.frozen_window
