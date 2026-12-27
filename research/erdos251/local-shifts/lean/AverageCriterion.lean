import AverageRule

/-!
Complete criterion with a variable budget. On the irrational
alternative all tests fail throughout arbitrarily late dyadic
intervals. A positive fraction of failures along a subsequence of
such intervals already suffices for that alternative.
-/
noncomputable section
namespace LocalShift251
open Finset Filter Remote251 Zero251

def Deficiency (B : Rule) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ a ≥ N, a ≤ C*(missing B a).card

variable {k : ℕ → ℕ} {B : Rule}

theorem full_failure (h : Bands id (Live B id)) : Deficiency B := by
  classical
  refine ⟨1,fun N => ?_⟩
  obtain ⟨a,l,b⟩ := h N
  have sub : range a ⊆ missing B a := by
    intro i hi
    have q := mem_range.mp hi
    exact mem_filter.mpr ⟨hi,b _ (by omega) (by simp only [id_eq]; omega)⟩
  refine ⟨a,l,?_⟩
  simpa only [card_range,one_mul] using card_le_card sub

theorem exclusion (g : Tendsto k atTop atTop) (h : Deficiency (averageRule k)) :
    type_of% @Erdos251.erdos_251 := by
  obtain ⟨C,l⟩ := h
  have ir : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
    obtain ⟨e,_,few⟩ := few_missing eq g
    obtain ⟨N,hN⟩ := eventually_atTop.1 (few (C*(2*e+1)))
    obtain ⟨a,b,d⟩ := l (N+1)
    have up := hN a (by omega)
    have low := Nat.mul_le_mul_right (2*e+1) d
    nlinarith only [b,up,low]
  change Irrational total
  rw [classicalTotal_eq] at ir
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

theorem displacement_iff (g : Tendsto k atTop atTop) :
    (type_of% @Erdos251.erdos_251) ↔ Bands id (Live (averageRule k) id) :=
  ⟨empty_of_irrational linear_regular,fun off => exclusion g (full_failure off)⟩

theorem deficiency_iff (g : Tendsto k atTop atTop) :
    (type_of% @Erdos251.erdos_251) ↔ Deficiency (averageRule k) :=
  ⟨fun ir => full_failure ((displacement_iff g).mp ir),exclusion g⟩

end LocalShift251
#print axioms LocalShift251.full_failure
#print axioms LocalShift251.exclusion
#print axioms LocalShift251.displacement_iff
#print axioms LocalShift251.deficiency_iff
