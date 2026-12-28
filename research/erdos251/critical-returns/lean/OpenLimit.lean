import JumpIdentity

/-!
The upper envelope of all initial frequencies is nondecreasing
in the radius. Its value from the left is exactly the supremum
of open frequencies, even when there are rational ties.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r R : ℝ} {M : ℕ}

theorem best_open_upper (x r : ℝ) : IsLUB (rates x r) (bestOpen x r) := by
  refine isLUB_csSup (exists_rate x r) ?_
  refine ⟨1,?_⟩
  rintro _ ⟨m,u,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast u),one_mul]
  have h : openCount x r m ≤ m := by
    unfold openCount
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact_mod_cast h

theorem open_above (l : r < R) : countZero x r M ≤ openCount x R M := by
  apply card_le_card
  intro i h
  obtain ⟨a,z,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,z,b.trans_lt l⟩

theorem smaller_capture (p : 0 < r) (s : Finset ℕ) (f : ∀ i ∈ s, strictHit x r i) :
    ∃ t : ℝ, 0 ≤ t ∧ t < r ∧ ∀ i ∈ s, inside (i*x) t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,p,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u,a,b,c⟩ := ih (fun j h => f j (mem_insert_of_mem h))
    obtain ⟨z,v⟩ := f i (mem_insert_self _ _)
    refine ⟨max u |(i:ℝ)*x-z|,a.trans (le_max_left _ _),max_lt b v,?_⟩
    intro j k
    rcases mem_insert.mp k with y|y
    · subst j
      exact ⟨z,le_max_right _ _⟩
    obtain ⟨w,l⟩ := c _ y
    exact ⟨w,l.trans (le_max_left _ _)⟩

theorem rate_order (x r : ℝ) : bestOpen x r ≤ bestClosed x r := by
  apply (best_open_upper x r).2
  rintro _ ⟨m,u,rfl⟩
  have k : openCount x r m ≤ countZero x r m := by
    apply card_le_card
    intro i h
    obtain ⟨a,z,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,z,b.le⟩
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr k) (Nat.cast_nonneg _))
    ((best_closed_upper x r).1 ⟨m,u,rfl⟩)

theorem strict_order (l : r < R) : bestClosed x r ≤ bestOpen x R := by
  apply (best_closed_upper x r).2
  rintro _ ⟨m,u,rfl⟩
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (open_above l)) (Nat.cast_nonneg _))
    ((best_open_upper x R).1 ⟨m,u,rfl⟩)

theorem left_limit (x : ℝ) (p : 0 < r) :
    IsLUB (bestClosed x '' Set.Ico 0 r) (bestOpen x r) := by
  constructor
  · rintro _ ⟨t,h,rfl⟩
    exact strict_order h.2
  intro v f
  apply (best_open_upper x r).2
  rintro _ ⟨m,u,rfl⟩
  let F := (Icc 1 m).filter (strictHit x r)
  obtain ⟨t,a,b,k⟩ := smaller_capture p F (fun _ h => (mem_filter.mp h).2)
  have h : openCount x r m ≤ countZero x t m := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,k i hi⟩
  have w := (best_closed_upper x t).1 (show (countZero x t m:ℝ)/m ∈ closedRates x t
    from ⟨m,u,rfl⟩)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)).trans
    (w.trans (f (Set.mem_image_of_mem _ (show t ∈ Set.Ico 0 r from ⟨a,b⟩))))

end Return251
#print axioms Return251.best_open_upper
#print axioms Return251.open_above
#print axioms Return251.smaller_capture
#print axioms Return251.rate_order
#print axioms Return251.strict_order
#print axioms Return251.left_limit
