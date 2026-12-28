import BlockApprox

/-!
One denominator block contributes absolute discrepancy at most
two. The upper and lower arcs are rounded in opposite directions
on the exact grid and the two partial endpoints are retained.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {x y r : ℝ} {z : ℚ}

theorem block_upper (p : (z.den:ℝ)^2*|x-z| ≤ 1) (v : 0 ≤ r) (y : ℝ) :
    ((visits (around z) x y r).card:ℝ) ≤ 2*z.den*r+2 := by
  let L := ⌈2*(z.den:ℝ)*r+1⌉
  have g : 0 ≤ L := Int.ceil_nonneg (by positivity)
  have u : (L:ℝ) < 2*z.den*r+1+1 := Int.ceil_lt_add_one _
  have m : (0:ℝ)<z.den := Nat.cast_pos.mpr z.den_pos
  by_cases a : L ≤ (z.den:ℤ)
  · let R : ℝ := L/(2*(z.den:ℝ))
    have e : 2*(z.den:ℝ)*R=L := mul_div_cancel₀ _ (by positivity)
    have l : 2*(z.den:ℝ)*r+1 ≤ 2*z.den*R := by rw [e];exact Int.le_ceil _
    have s : visits (around z) x y r ⊆ arcVisits (around z) z (shiftedCenter x y z) R := by
      intro i h
      obtain ⟨k,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨k,larger_arc (by positivity) (centered_shift p k y) l b⟩
    have c := card_le_card s
    rw [exact_mesh _ _ _ a e] at c
    have k : ((visits (around z) x y r).card:ℝ) ≤ L := by
      exact_mod_cast (show ((visits (around z) x y r).card:ℤ) ≤ L by omega)
    linarith only [u,k]
  have c : (visits (around z) x y r).card ≤ z.den := by
    simpa [around,Int.card_Ico] using
      (card_le_card (show visits (around z) x y r ⊆ around z from filter_subset _ _))
  have k : ((visits (around z) x y r).card:ℝ) ≤ L := by
    exact_mod_cast (show ((visits (around z) x y r).card:ℤ) ≤ L by omega)
  linarith only [u,k]

theorem block_lower (p : (z.den:ℝ)^2*|x-z| ≤ 1) (v : r ≤ 1/2) (y : ℝ) :
    2*z.den*r-2 ≤ ((visits (around z) x y r).card:ℝ) := by
  let L := ⌊2*(z.den:ℝ)*r-1⌋
  have u : 2*(z.den:ℝ)*r-1 < L+1 := Int.lt_floor_add_one _
  have w : (L:ℝ) ≤ 2*(z.den:ℝ)*r-1 := Int.floor_le _
  have m : (0:ℝ)<z.den := Nat.cast_pos.mpr z.den_pos
  have a : L ≤ (z.den:ℤ) := by
    have l : (L:ℝ) ≤ z.den := by linarith only [w,mul_le_mul_of_nonneg_left v m.le]
    exact_mod_cast l
  let R : ℝ := L/(2*(z.den:ℝ))
  have e : 2*(z.den:ℝ)*R=L := mul_div_cancel₀ _ (by positivity)
  have l : 2*(z.den:ℝ)*R ≤ 2*z.den*r-1 := e.le.trans w
  have s : arcVisits (around z) z (shiftedCenter x y z) R ⊆ visits (around z) x y r := by
    intro i h
    obtain ⟨k,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨k,smaller_arc (by positivity) (centered_shift p k y) l b⟩
  have c := card_le_card s
  rw [exact_mesh _ _ _ a e] at c
  have k : (L:ℝ) ≤ (visits (around z) x y r).card := by
    exact_mod_cast (show L ≤ ((visits (around z) x y r).card:ℤ) by omega)
  linarith only [u,k]

end Projective251
#print axioms Projective251.block_upper
#print axioms Projective251.block_lower
