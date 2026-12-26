import SeparatePrefix

/-!
Once the first half is specified, the remaining omission budget is
spent on the n positions of the second half.
-/
namespace Zero251
open Finset

noncomputable def level (n k d e : ℕ) := (sample n k d).filter (fun A => (early n A).card = e)

variable {n k b d e : ℕ}

theorem completion_count (E : Finset ℕ) (h : E.card = e) (n k d : ℕ) :
    ((level n k d e).filter (fun A => early n A = E)).card ≤ n.choose (k-e) := by
  let F := (level n k d e).filter (fun A => early n A = E)
  have sub (A : Finset ℕ) (ha : A ∈ F) : E ⊆ A := by
    rw [← (mem_filter.mp ha).2]
    exact filter_subset _ _
  have goal : F.card ≤ (powersetCard (k-e) (Ico n (2*n))).card := by
    refine card_le_card_of_injOn (fun A => A \ E) ?_ ?_
    · intro A ha
      have info := mem_sample.mp (mem_filter.mp (mem_filter.mp ha).1).1
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro i hi
        obtain ⟨z,ne⟩ := mem_sdiff.mp hi
        have le : n ≤ i := le_of_not_gt (fun l => ne (by
          rw [← (mem_filter.mp ha).2]
          exact mem_filter.mpr ⟨z,l⟩))
        exact mem_Ico.mpr ⟨le,mem_range.mp (info.1.1 z)⟩
      · rw [card_sdiff_of_subset (sub A ha),info.1.2,h]
    · intro A ha C hc eq
      change A \ E = C \ E at eq
      ext i
      by_cases u : i ∈ E
      · exact iff_of_true (sub A ha u) (sub C hc u)
      · have t := Finset.ext_iff.mp eq i
        simpa [u] using t
  rw [card_powersetCard,Nat.card_Ico,show 2*n-n=n by omega] at goal
  exact goal

theorem Safe.level_size (s : Safe n k b d) (e : ℕ) :
    (level n k d e).card ≤ (2*b)^e * n.choose (k-e) := by
  have maps : (level n k d e : Set (Finset ℕ)).MapsTo (early n) (prefixes n k d e) := by
    intro A ha
    obtain ⟨z,y⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ z,y⟩
  rw [card_eq_sum_card_fiberwise maps]
  have h := sum_le_sum (s := prefixes n k d e) (fun E he =>
    completion_count E (mem_filter.mp he).2 n k d)
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (s.prefix_bound e))

theorem Safe.many (s : Safe n k b d)
    (many : ∀ A ∈ sample n k d, 2 ≤ (early n A).card) :
    (sample n k d).card ≤ ∑ j ∈ Ico 2 (k+1), (2*b)^j * n.choose (k-j) := by
  have maps : (sample n k d : Set (Finset ℕ)).MapsTo (fun A => (early n A).card)
      (Ico 2 (k+1)) := by
    intro A ha
    have l : (early n A).card ≤ A.card := card_filter_le _ _
    rw [(mem_sample.mp ha).1.2] at l
    exact mem_Ico.mpr ⟨many A ha,Nat.lt_succ_of_le l⟩
  rw [card_eq_sum_card_fiberwise maps]
  exact sum_le_sum fun e _ => s.level_size e

end Zero251
#print axioms Zero251.completion_count
#print axioms Zero251.Safe.level_size
#print axioms Zero251.Safe.many
