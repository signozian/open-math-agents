import EndpointShifts

/-!
Counts of exact returns recover the two endpoint corrections,
without a case distinction for rational steps.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q : ℕ}

theorem Critical.upper_count (g : Critical x r p q) (M : ℕ) :
    (edgeSet x r (M+q)).card = (edgeSet x 0 M).card+1 := by
  have y : edgeSet x r (M+q) =
      insert q ((edgeSet x 0 M).image (fun m => m+q)) := by
    ext n
    rw [mem_insert,mem_image]
    constructor
    · intro w
      obtain ⟨e,d⟩ := mem_filter.mp w
      have v := (mem_Icc.mp e).2
      rcases (g.right_late d).eq_or_lt with k|k
      · exact Or.inl k.symm
      have a : endpoint x 0 (n-q) := (g.right_shift _).mp (by rwa [Nat.sub_add_cancel k.le])
      exact Or.inr ⟨n-q,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,a⟩,by omega⟩
    rintro (e|⟨m,h,e⟩)
    · subst n
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨g.pos,by omega⟩,p,g.residual⟩
    subst n
    obtain ⟨k,a⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp k
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(g.right_shift _).mpr a⟩
  have z : q ∉ (edgeSet x 0 M).image (fun m => m+q) := by
    intro b
    obtain ⟨m,c,d⟩ := mem_image.mp b
    have t := (mem_Icc.mp (mem_filter.mp c).1).1
    omega
  rw [y,card_insert_of_notMem z,card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]

theorem Critical.lower_count (g : Critical x r p q) (M : ℕ) :
    (edgeSet x (-r) M).card = (edgeSet x 0 (M+q)).card := by
  have y : (edgeSet x (-r) M).image (fun m => m+q) = edgeSet x 0 (M+q) := by
    ext n
    rw [mem_image]
    constructor
    · rintro ⟨m,h,e⟩
      subst n
      obtain ⟨k,a⟩ := mem_filter.mp h
      obtain ⟨l,u⟩ := mem_Icc.mp k
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(g.left_shift _).mp a⟩
    intro v
    obtain ⟨b,h⟩ := mem_filter.mp v
    obtain ⟨l,u⟩ := mem_Icc.mp b
    have k := g.exact_late l h
    have a : endpoint x (-r) (n-q) := (g.left_shift _).mpr (by rwa [Nat.sub_add_cancel k.le])
    exact ⟨n-q,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,a⟩,by omega⟩
  rw [← y,card_image_of_injective _ (by intro i j h;exact Nat.add_right_cancel h)]

end Return251
#print axioms Return251.Critical.upper_count
#print axioms Return251.Critical.lower_count
