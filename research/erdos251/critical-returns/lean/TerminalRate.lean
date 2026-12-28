import FareyOptimum

/-!
At the last positive critical error of a rational orbit the open
interval contains only exact returns. The optimizing frequency is
the reciprocal period.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q n : ℕ} {a : ℚ}

theorem terminal_hit (e : x=a) (h : 0<r) (k : r ≤ 1/(a.den:ℝ)) :
    strictHit x r n ↔ endpoint x 0 n := by
  constructor
  · rintro ⟨z,y⟩
    have v : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
    have u := (lt_div_iff₀ v).mp (y.trans_le k)
    rw [← abs_of_pos v,← abs_mul,sub_mul,mul_assoc,mul_comm x,cleared e] at u
    have f : (n:ℤ)*a.num-z*a.den=0 := by
      by_contra t
      exact u.not_ge (by exact_mod_cast Int.one_le_abs t)
    have b : (n:ℝ)*a.num-z*a.den=0 := by exact_mod_cast f
    rw [← cleared e] at b
    refine ⟨z,?_⟩
    apply mul_right_cancel₀ v.ne'
    linarith only [b]
  rintro ⟨z,y⟩
  exact ⟨z,by rw [y,abs_zero];exact h⟩

theorem terminal_count (e : x=a) (h : 0 < r) (k : r ≤ 1/(a.den:ℝ)) (n : ℕ) :
    openCount x r n = n/a.den := by
  rw [← rational_count e,openCount,edgeSet]
  congr 1
  ext i
  rw [mem_filter,mem_filter,terminal_hit e h k]

theorem terminal_best (e : x=a) (h : 0 < r) (k : r ≤ 1/(a.den:ℝ)) :
    IsGreatest (rates x r) (1/a.den) := by
  constructor
  · refine ⟨a.den,a.den_pos,?_⟩
    rw [terminal_count e h k,Nat.div_self a.den_pos,Nat.cast_one]
  rintro _ ⟨n,s,rfl⟩
  have f := (Nat.cast_pos (α:=ℝ)).mpr a.den_pos
  rw [terminal_count e h k,div_le_div_iff₀ (by exact_mod_cast s) f,one_mul]
  exact_mod_cast Nat.div_mul_le_self n a.den

theorem Critical.rational_peak (g : Critical x r p q) (e : x=a) :
    ∃ y : ℝ, IsGreatest (rates x r) y := by
  rcases le_or_gt r (1/(a.den:ℝ)) with d|d
  · exact ⟨_,terminal_best e g.active d⟩
  have k := g.exact_late a.den_pos ((aligned e).mpr (dvd_refl _))
  obtain ⟨s,f⟩ := farey_exists (show 1<a.den by have := g.pos;omega)
  exact ⟨_,f.maximum e g d⟩

end Return251
#print axioms Return251.terminal_hit
#print axioms Return251.terminal_count
#print axioms Return251.terminal_best
#print axioms Return251.Critical.rational_peak
