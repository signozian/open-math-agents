import ManyHits

/-!
A finite test for the full prime sum with no completely unedited
first half. At every positive denominator, a single strict bound
on this count is sufficient.
-/
noncomputable section
namespace Zero251
open Finset Erase251 Remote251

theorem Safe.abundant {n k b d : ℕ} (s : Safe n k b d) {a : ℤ}
    (grid : (d:ℝ)*classicalTotal = a) :
    n.choose (k-1) ≤ 2*(sample n k d).card := by
  let R := powersetCard (k-1) (Ico (n+b+1) (2*n))
  have space := s.space
  have hk := s.omit_one
  have len : R.card = (n-(b+1)).choose (k-1) := by
    unfold R
    rw [card_powersetCard,Nat.card_Ico,show 2*n-(n+b+1) = n-(b+1) by omega]
  have no (A : Finset ℕ) (ha : A ∈ R) : 0 ∉ A :=
    fun h => by have := (mem_Ico.mp ((mem_powersetCard.mp ha).1 h)).1; omega
  have sub : R.card ≤ (sample n k d).card := by
    refine card_le_card_of_injOn (fun A => insert 0 A) ?_ ?_
    · intro A ha
      obtain ⟨loc,num⟩ := mem_powersetCard.mp ha
      have apart : (0:ℕ) ∉ A := no A ha
      have bound : insert 0 A ⊆ range (2*n) := by
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact mem_range.mpr (by omega)
        · exact mem_range.mpr (mem_Ico.mp (loc h)).2
      have size : (insert 0 A).card = k := by rw [card_insert_of_notMem apart,num]; omega
      refine mem_sample.mpr ⟨⟨bound,size⟩,⟨0,mem_filter.mpr ⟨mem_insert_self _ _,by omega⟩⟩,
        s.protected_hit grid bound size (mem_insert_self _ _) ?_⟩
      intro i hi ne
      exact (mem_Ico.mp (loc ((mem_insert.mp hi).resolve_left ne))).1
    · intro A ha C hc eq
      change insert 0 A = insert 0 C at eq
      have h := congrArg (fun E : Finset ℕ => E.erase 0) eq
      simpa only [erase_insert (no A ha),erase_insert (no C hc)] using h
  rw [len] at sub
  exact s.reserve.trans (Nat.mul_le_mul_left _ sub)

def Deficit : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n k b : ℕ, Safe n k b d ∧
    2*(sample n k d).card < n.choose (k-1)

theorem sufficient (test : Deficit) : Irrational classicalTotal := by
  by_contra rat
  obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
  obtain ⟨n,k,b,s,loss⟩ := test q.den q.den_pos
  have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  exact loss.not_ge (s.abundant grid)

theorem pinned (test : Deficit) : type_of% @Erdos251.erdos_251 := by
  have h := sufficient test
  change Irrational total
  rw [classicalTotal_eq] at h
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

end Zero251
#print axioms Zero251.Safe.abundant
#print axioms Zero251.sufficient
#print axioms Zero251.pinned
