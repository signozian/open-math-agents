import EndpointTotals

/-!
The last level is occupied whenever there is a hit at that level
before the cut. In particular it is occupied at an exact return
and also one critical denominator later.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q M i : ℕ}

theorem Critical.complete (g : Critical x r p q) (s : 0 < i) (l : i ≤ M)
    (h : touched x r i) (a : level r i = level r M) :
    (halfSet x r M).card = number r M := by
  let f := fun n : ℕ => level r n
  have u : Icc (1:ℤ) (level r M) ⊆ (halfSet x r M).image f := by
    intro j b
    obtain ⟨c,d⟩ := mem_Icc.mp b
    rcases d.eq_or_lt with k|k
    · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨s,l⟩,h⟩,a.trans k.symm⟩
    obtain ⟨m,t,e⟩ := g.onto j
    have v : 0 < m := by
      by_contra! y
      have z := g.level_mono y
      rw [e,level_zero] at z
      omega
    have w : m < M := by
      by_contra! y
      have z := g.level_mono y
      rw [e] at z
      omega
    refine mem_image.mpr ⟨m.toNat,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
    · rwa [Int.toNat_of_nonneg v.le]
    unfold f
    rwa [Int.toNat_of_nonneg v.le]
  have d := (card_le_card u).trans card_image_le
  rw [Int.card_Icc,add_sub_cancel_right] at d
  exact (g.card M).1.antisymm d

theorem Critical.return_levels (g : Critical x r p q) (e : endpoint x 0 i) :
    level r i = level r (i+q:ℕ) := by
  obtain ⟨a,w⟩ := exact_iff.mp e
  have d : 2*(i:ℝ)*r = ((2*(line p q i a):ℤ):ℝ) := by
    have h := g.shear i a
    rw [Int.cast_natCast,w,sub_self,mul_zero,add_zero] at h
    push_cast
    linarith only [h]
  rw [level,level,Int.cast_natCast,d,Int.floor_intCast,eq_comm,Int.floor_eq_iff]
  push_cast at d ⊢
  have f := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) g.active.le
  constructor <;> linarith only [f,d,g.narrow]

theorem Critical.closed_on_return (g : Critical x r p q)
    (s : 0 < i) (e : endpoint x 0 i) :
    countZero x r (i+q) = number r (i+q) + ((edgeSet x 0 i).card+1) := by
  rw [g.closed,g.upper_count,g.complete s (Nat.le_add_right _ _) (g.zero_touch e)
    (g.return_levels e)]

end Return251
#print axioms Return251.Critical.complete
#print axioms Return251.Critical.return_levels
#print axioms Return251.Critical.closed_on_return
