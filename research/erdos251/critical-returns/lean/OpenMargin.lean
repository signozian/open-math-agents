import FirstExcess

/-!
The open count never exceeds the real circular prediction. When
the prediction itself is integral, a hit at the last time would
force an exact central return.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {M q : ℕ}

theorem number_floor (g : Critical x r p q) (M : ℕ) :
    (number r M:ℤ) = ⌊2*(M:ℝ)*r⌋ := by
  have s : 0 ≤ ⌊2*(M:ℝ)*r⌋ := Int.floor_nonneg.mpr
    (mul_nonneg (by positivity) g.active.le)
  rw [number,level,Int.cast_natCast,Int.toNat_of_nonneg s]

theorem predicted (g : Critical x r p q) (M : ℕ) :
    (number r M:ℝ) ≤ 2*M*r ∧ 2*M*r < (number r M:ℝ)+1 := by
  have u := Int.floor_eq_iff.mp (number_floor g M).symm
  simpa only [Int.cast_natCast] using u

theorem Critical.open_margin (g : Critical x r p q) (M : ℕ) :
    (openCount x r M:ℝ)+(edgeSet x 0 (M+q)).card ≤ 2*M*r ∧
      2*M*r < (openCount x r M:ℝ)+(edgeSet x 0 (M+q)).card+2 := by
  have c := g.card M
  rw [g.opened,g.lower_count] at c
  have y : (openCount x r M:ℝ)+(edgeSet x 0 (M+q)).card ≤ number r M := by exact_mod_cast c.1
  have w : (number r M:ℝ) ≤ (openCount x r M:ℝ)+(edgeSet x 0 (M+q)).card+1 :=
    by exact_mod_cast c.2
  obtain ⟨a,b⟩ := predicted g M
  exact ⟨y.trans a,by linarith only [b,w]⟩

theorem Critical.aligned_hit (g : Critical x r p q)
    (h : strictHit x r M) {z : ℤ} (u : 2*(M:ℝ)*r=z) : endpoint x 0 M := by
  obtain ⟨a,l⟩ := h
  have e : ((z-2*line p q M a:ℤ):ℝ) = 2*q*((M:ℝ)*x-a) := by
    have s := g.shear M a
    push_cast at s ⊢
    linarith only [u,s]
  have t : (0:ℝ)<2*q := by have := g.pos;positivity
  have d : z-2*line p q M a = 0 := by
    by_contra no
    have b : (1:ℝ) ≤ |((z-2*line p q M a:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs no
    rw [e,abs_mul,abs_of_pos t] at b
    exact g.narrow.not_ge (b.trans (mul_le_mul_of_nonneg_left l.le t.le))
  rw [d,Int.cast_zero] at e
  exact ⟨a,(mul_eq_zero.mp e.symm).resolve_left t.ne'⟩

end Return251
#print axioms Return251.number_floor
#print axioms Return251.predicted
#print axioms Return251.Critical.open_margin
#print axioms Return251.Critical.aligned_hit
