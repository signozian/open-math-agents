import OpenMargin

/-!
The open frequency is strictly below twice the critical radius at
every positive length, including lengths at which the real prediction
itself is integral.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {M q : ℕ}

theorem omit_last (l : 0 < M) (h : ¬strictHit x r M) :
    openCount x r M = openCount x r (M-1) := by
  have e : (Icc 1 M).filter (strictHit x r) =
      (Icc 1 (M-1)).filter (strictHit x r) := by
    ext i
    simp only [mem_filter,mem_Icc]
    by_cases a : i=M
    · simp [a,h]
    constructor <;> rintro ⟨⟨b,c⟩,d⟩ <;> exact ⟨⟨b,by omega⟩,d⟩
  rw [openCount,openCount,e]

theorem Critical.strict (g : Critical x r p q) (l : 0 < M) :
    (openCount x r M:ℝ) < 2*M*r := by
  by_cases t : strictHit x r M
  · have u := (g.open_margin M).1
    have w := Nat.cast_nonneg (α:=ℝ) (edgeSet x 0 (M+q)).card
    by_contra! s
    have f : 2*(M:ℝ)*r = ((openCount x r M:ℤ):ℝ) := by
      rw [Int.cast_natCast]
      linarith only [s,w,u]
    have a := g.aligned_hit t f
    have b : 0 < (edgeSet x 0 (M+q)).card :=
      card_pos.mpr ⟨M,mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,a⟩⟩
    linarith only [s,u,(Nat.cast_pos (α:=ℝ)).mpr b]
  rw [omit_last l t]
  have u := (g.open_margin (M-1)).1
  have w := Nat.cast_nonneg (α:=ℝ) (edgeSet x 0 (M-1+q)).card
  rw [Nat.cast_sub l,Nat.cast_one] at u
  linarith only [u,w,g.active]

theorem Critical.near_open (g : Critical x r p q) (h : Irrational x) (M : ℕ) :
    2*M*r < (openCount x r M:ℝ)+2 := by
  simpa only [irrational_count h,Nat.cast_zero,add_zero] using (g.open_margin M).2

end Return251
#print axioms Return251.omit_last
#print axioms Return251.Critical.strict
#print axioms Return251.Critical.near_open
