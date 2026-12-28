import EdgeCounts

/-!
An occurrence exactly at either boundary differs from an exact
return to zero by the denominator of the critical approximation.
No positive exact return precedes that denominator.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x r : ℝ} {p : ℤ} {q m : ℕ}

theorem exact_iff : endpoint x 0 m ↔ ∃ z : ℤ, (m:ℝ)*x=z := by
  simp [endpoint,sub_eq_zero]

theorem Critical.zero_touch (g : Critical x r p q)
    (t : endpoint x 0 m) : touched x r m := by
  obtain ⟨z,h⟩ := t
  refine ⟨z,?_⟩
  rw [between,Int.cast_natCast,h]
  exact ⟨neg_nonpos.mpr g.active.le,g.active⟩

theorem Critical.exact_late (g : Critical x r p q) (s : 0 < m) (t : endpoint x 0 m) :
    q < m := lt_of_not_ge fun y => g.initial_miss s y (g.zero_touch t)

theorem Critical.right_shift (g : Critical x r p q) (m : ℕ) :
    endpoint x r (m+q) ↔ endpoint x 0 m := by
  constructor
  · rintro ⟨a,e⟩
    refine ⟨a-p,?_⟩
    push_cast at e ⊢
    linarith only [e,g.residual]
  rintro ⟨a,e⟩
  refine ⟨a+p,?_⟩
  push_cast
  linarith only [e,g.residual]

theorem Critical.left_shift (g : Critical x r p q) (m : ℕ) :
    endpoint x (-r) m ↔ endpoint x 0 (m+q) := by
  constructor
  · rintro ⟨a,e⟩
    refine ⟨a+p,?_⟩
    push_cast
    linarith only [e,g.residual]
  rintro ⟨a,e⟩
  refine ⟨a-p,?_⟩
  push_cast at e ⊢
  linarith only [e,g.residual]

theorem Critical.right_late (g : Critical x r p q) (e : endpoint x r m) : q ≤ m := by
  by_contra! s
  have t : endpoint x 0 (q-m) := by
    obtain ⟨a,y⟩ := e
    refine ⟨p-a,?_⟩
    rw [Nat.cast_sub s.le,Int.cast_sub]
    linarith only [y,g.residual]
  exact (g.exact_late (Nat.sub_pos_of_lt s) t).not_ge (Nat.sub_le _ _)

end Return251
#print axioms Return251.exact_iff
#print axioms Return251.Critical.zero_touch
#print axioms Return251.Critical.exact_late
#print axioms Return251.Critical.right_shift
#print axioms Return251.Critical.left_shift
#print axioms Return251.Critical.right_late
