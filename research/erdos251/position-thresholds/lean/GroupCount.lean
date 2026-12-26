import Mathlib.Tactic

/-!
Every repeated averaging operation within a group produces another
overlap. This counts all repetitions after the first in each group.
-/
namespace Bridge251
open Finset
variable {ι κ : Type*} [DecidableEq κ]

theorem incidence (A : Finset ι) (B : Finset κ) (E : ι → Finset κ)
    (sub : ∀ i ∈ A, E i ⊆ B) :
    ∑ i ∈ A, (E i).card = ∑ j ∈ B, (A.filter (fun i => j ∈ E i)).card := by
  calc
    _ = ∑ i ∈ A, ∑ j ∈ B, if j ∈ E i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have eq : B.filter (fun j => j ∈ E i) = E i := by
        ext j
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun h => sub i hi h)
      simp [eq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp

theorem repeated (A : Finset ι) (B : Finset κ) (E : ι → Finset κ)
    (sub : ∀ i ∈ A, E i ⊆ B) (r : ℕ) (h : ∀ i ∈ A, r ≤ (E i).card) :
    A.card*r ≤ B.card + ∑ j ∈ B, ((A.filter (fun i => j ∈ E i)).card - 1) := by
  have lower : A.card*r ≤ ∑ i ∈ A, (E i).card := by
    simpa using sum_le_sum h
  rw [incidence A B E sub] at lower
  refine lower.trans ?_
  calc
    _ ≤ ∑ j ∈ B, (1 + ((A.filter (fun i => j ∈ E i)).card - 1)) :=
      sum_le_sum fun _ _ => by omega
    _ = _ := by rw [sum_add_distrib]; simp

end Bridge251
#print axioms Bridge251.incidence
#print axioms Bridge251.repeated
