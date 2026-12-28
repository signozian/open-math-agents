import BlockCount

/-!
List the rational blocks with multiplicity. The discrepancy
bound sums directly over the list and does not depend on the
initial phase or on the order of the blocks.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def extent (b : List ℚ) : ℤ := (b.map fun z => (z.den:ℤ)).sum

theorem extent_nonneg (b : List ℚ) : 0 ≤ extent b := by
  induction b with
  | nil => simp [extent]
  | cons z b ih =>
    rw [show extent (z::b)=z.den+extent b by simp [extent]]
    exact add_nonneg (by positivity) ih

theorem visit_shift (L M : ℤ) (x y r : ℝ) :
    (visits (Ico L (L+M)) x y r).card =
      (visits (Ico 0 M) x (L*x+y) r).card := by
  have e : (visits (Ico 0 M) x (L*x+y) r).image (fun j : ℤ => L+j) =
      visits (Ico L (L+M)) x y r := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨j,a,rfl⟩
      obtain ⟨l,b⟩ := mem_filter.mp a
      have w := mem_Ico.mp l
      refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
      rw [Int.cast_add,show ((L:ℝ)+j)*x+y=j*x+(L*x+y) by ring]
      exact b
    intro h
    obtain ⟨l,b⟩ := mem_filter.mp h
    have w := mem_Ico.mp l
    refine ⟨i-L,mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩,by omega⟩
    rw [Int.cast_sub,show ((i:ℝ)-L)*x+(L*x+y)=i*x+y by ring]
    exact b
  rw [← e,card_image_of_injOn]
  intro i _ j _ h
  exact add_left_cancel h

theorem visit_split (L M N : ℤ) (x y r : ℝ) (p : 0 ≤ M) (q : 0 ≤ N) :
    (visits (Ico L (L+(M+N))) x y r).card =
    (visits (Ico 0 M) x (L*x+y) r).card +
    (visits (Ico (L+M) (L+M+N)) x y r).card := by
  rw [← visit_shift,← add_assoc,← Ico_union_Ico_eq_Ico (show L ≤ L+M by omega)
    (show L+M ≤ L+M+N by omega)]
  unfold visits
  rw [filter_union,card_union_of_disjoint
    (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]

theorem block_list (b : List ℚ) (x r : ℝ) (p : 0 ≤ r) (u : r ≤ 1/2)
    (a : ∀ z ∈ b, (z.den:ℝ)^2*|x-(z:ℝ)| ≤ 1) (L : ℤ) (y : ℝ) :
    |((visits (Ico L (L+extent b)) x y r).card:ℝ)-2*extent b*r| ≤ 2*b.length := by
  induction b generalizing L with
  | nil => simp [visits,extent]
  | cons z b ih =>
    have v := a z (by simp)
    have e := ih (fun q h => a q (by simp [h])) (L+z.den)
    have c := block_upper v p (L*x+y)
    have d := block_lower v u (L*x+y)
    rw [show extent (z::b)=(z.den:ℤ)+extent b by simp [extent],
      visit_split _ _ _ _ _ _ (by positivity) (extent_nonneg b),List.length_cons]
    unfold around at c d
    push_cast
    rw [abs_le]
    constructor <;> linarith only [c,d,(abs_le.mp e).1,(abs_le.mp e).2]

end Projective251
#print axioms Projective251.extent_nonneg
#print axioms Projective251.visit_shift
#print axioms Projective251.visit_split
#print axioms Projective251.block_list
