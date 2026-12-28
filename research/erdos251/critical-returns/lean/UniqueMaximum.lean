import OpenSupremum

/-!
At a sufficiently accurate critical approximation, the unique
maximizer for the closed arc is the first return. The open arc
obeys a strictly smaller uniform bound.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q A : ℕ}

theorem Critical.isolate (g : Critical x r p q)
    (k : 3*(q:ℝ)*r < 1) : Isolated x r q := by
  rintro i s t ⟨z,w⟩
  obtain ⟨a,c,h⟩ := g.primitive
  have b : (q:ℤ)*z ≠ p*i := by
    intro e
    have k : (q:ℤ) ∣ (i:ℤ) := by
      refine ⟨(i:ℤ)*c-z*a,?_⟩
      linear_combination -(i:ℤ)*h + a*e
    exact t.not_ge (Nat.le_of_dvd s (Int.natCast_dvd_natCast.mp k))
  have y : (1:ℝ) ≤ |(q:ℝ)*z-p*i| :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr b)
  have u := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) q)
  have d := mul_le_mul_of_nonneg_right (by exact_mod_cast t.le : (i:ℝ) ≤ q) g.active.le
  have e : (q:ℝ)*z-p*i = i*r-q*(i*x-z) := by rw [← g.residual];ring
  rw [e] at y
  have v := y.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),abs_of_pos g.active] at v
  linarith only [u,v,d,k]

theorem Critical.unique_max (g : Critical x r p q)
    (k : 3*(q:ℝ)*r < 1) : Profile x r q 1 := by
  have b := g.pos
  apply (g.isolate k).profile b g.active.le
  · intro a t
    have z : a=1 := by have := mem_Icc.mp t;omega
    rw [z,one_mul]
    exact ⟨p,by rw [g.residual,abs_of_pos g.active]⟩
  apply no_integer_between _ _ (2*p)
  all_goals
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast b : (1:ℝ) ≤ q) g.active.le
    push_cast
    linarith only [g.residual,g.active,h,k]

theorem Critical.jump (g : Critical x r p q) (a : 3 ≤ A)
    (w : (A:ℝ)*q*r < 1) :
    Profile x r q 1 ∧ ∀ M : ℕ, 0 < M → (A:ℝ)*q*openCount x r M < 2*(M:ℝ) := by
  have k : 3*(q:ℝ)*r < 1 := by
    have y := g.active
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a : (3:ℝ) ≤ A) (by positivity)) y.le) w
  refine ⟨g.unique_max k,?_⟩
  intro M p
  have l : 0 < (A:ℝ)*q := by
    have hq := g.pos
    have ha : 0 < A := by omega
    positivity
  have u := mul_lt_mul_of_pos_left (g.strict p) l
  have v := mul_lt_mul_of_pos_right w (Nat.cast_pos.mpr p : (0:ℝ)<M)
  linarith only [u,v]

end Return251
#print axioms Return251.Critical.isolate
#print axioms Return251.Critical.unique_max
#print axioms Return251.Critical.jump
