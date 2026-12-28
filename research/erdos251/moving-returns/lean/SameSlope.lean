import MovingPoint

/-!
At a zero determinant the denominator either stays fixed or halves.
The corresponding error doubles or stays fixed, respectively.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

variable {p r : Point}

theorem Point.follows (z : p.det r = 0) :
    (p.q=r.q ∧ r.a=2*p.a) ∨ (p.q=2*r.q ∧ r.a=p.a) := by
  have e := sub_eq_zero.mp z
  have f : r.q ∣ p.q := r.red.symm.dvd_of_dvd_mul_right
    (by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have g : p.q ∣ 2*r.q := p.red.symm.dvd_of_dvd_mul_right
    (by rw [← e];exact dvd_mul_right _ _)
  have a : r.q ≤ p.q := Int.le_of_dvd p.pos f
  have b : p.q ≤ 2*r.q := Int.le_of_dvd (by have := r.pos;omega) g
  rcases a.eq_or_lt with u|u
  · left
    refine ⟨u.symm, mul_left_cancel₀ p.pos.ne' ?_⟩
    rw [e,u]
    ring
  right
  have j : r.q ∣ p.q-r.q := dvd_sub f (dvd_refl _)
  have v := Int.le_of_dvd (sub_pos.mpr u) j
  have k : p.q = 2*r.q := by omega
  refine ⟨k,mul_left_cancel₀ p.pos.ne' ?_⟩
  rw [e,k]

theorem Point.follow_errors (z : p.det r = 0) (y : ℝ) :
    (p.q=r.q ∧ r.a=2*p.a ∧ r.signed (2*y) = 2*p.signed y) ∨
    (p.q=2*r.q ∧ r.a=p.a ∧ r.signed (2*y) = p.signed y) := by
  rcases Point.follows z with ⟨u,v⟩|⟨u,v⟩
  · left
    refine ⟨u,v,?_⟩
    unfold Point.signed
    rw [u,v]
    push_cast
    ring
  · right
    refine ⟨u,v,?_⟩
    unfold Point.signed
    rw [u,v]
    push_cast
    ring

end Parity251
#print axioms Parity251.Point.follows
#print axioms Parity251.Point.follow_errors
