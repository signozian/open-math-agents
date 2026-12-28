import StrictOpen

/-!
For a rational step of reduced denominator d the gap between the
open frequency and twice the radius always exceeds the reciprocal
square of d. This is uniform over all lengths.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {M q : ℕ} {a : ℚ}

theorem Critical.integral_margin (g : Critical x r p q) (e : x=a)
    (s : 0 < M) : (1:ℝ) ≤ a.den*(2*M*r-openCount x r M) := by
  obtain ⟨z,u⟩ := exact_iff.mp ((aligned e).mpr (dvd_refl a.den))
  let i : ℤ := 2*M*line p q a.den z-(a.den:ℤ)*openCount x r M
  have w : (a.den:ℝ)*(2*M*r-openCount x r M) = i := by
    have f := g.shear a.den z
    rw [Int.cast_natCast,u,sub_self,mul_zero,add_zero] at f
    unfold i
    push_cast
    linarith only [congrArg (fun t : ℝ => (M:ℝ)*t) f]
  have d : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  have v : (0:ℝ) < i := w ▸ mul_pos d (sub_pos.mpr (g.strict s))
  have h : 0 < i := by exact_mod_cast v
  rw [w]
  exact_mod_cast (show 1 ≤ i by omega)

theorem Critical.scaled_margin (g : Critical x r p q) (e : x=a)
    (s : 0 < M) : (M:ℝ) < (a.den:ℝ)^2*(2*M*r-openCount x r M) := by
  have d : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  rcases lt_or_ge M a.den with y|y
  · have k : (M:ℝ) < a.den := by exact_mod_cast y
    rw [sq,mul_assoc]
    exact k.trans_le (le_mul_of_one_le_right d.le (g.integral_margin e s))
  let t := (M+q)/a.den
  have m : 1 ≤ t := (Nat.le_div_iff_mul_le a.den_pos).mpr (by rw [one_mul];omega)
  have w : M+q < (t+1)*a.den := (Nat.div_lt_iff_lt_mul a.den_pos).mp (Nat.lt_succ_self _)
  have u := g.exact_late a.den_pos ((aligned e).mpr (dvd_refl _))
  have b : t+1 ≤ a.den*t := by
    have f : 2 ≤ a.den := by have := g.pos;omega
    have k := Nat.mul_le_mul_right t f
    omega
  have l : M < a.den^2*t := by
    have k := w.trans_le (Nat.mul_le_mul_right _ b)
    rw [show a.den*t*a.den=a.den^2*t by ring] at k
    omega
  have h := (g.open_margin M).1
  rw [rational_count e] at h
  have c : (t:ℝ) ≤ 2*M*r-openCount x r M := by unfold t;linarith only [h]
  exact (by exact_mod_cast l : (M:ℝ) < (a.den:ℝ)^2*t).trans_le
    (mul_le_mul_of_nonneg_left c (sq_nonneg _))

end Return251
#print axioms Return251.Critical.integral_margin
#print axioms Return251.Critical.scaled_margin
