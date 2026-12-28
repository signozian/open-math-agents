import MovingPoint

/-!
Two signed errors below the prescribed budget give a unit
determinant whenever the rational approximation changes.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Oriented (p r : Point) (y z : ℝ) : Prop :=
  (p.det r=1 ∧ 0<p.signed y ∧ r.signed z<0) ∨
  (p.det r= -1 ∧ p.signed y<0 ∧ 0<r.signed z)

variable {p r : Point} {y z : ℝ}

theorem oriented_of_bounds (h : p.det r ≠ 0) (e : z=2*y)
    (s : 2*(r.q:ℝ)*p.err y<1) (t : (p.q:ℝ)*r.err z<1) :
    Oriented p r y z := by
  have f := p.identity r y
  rw [← e] at f
  have a : |2*(r.q:ℝ)*p.signed y| < 1 := by
    rw [abs_mul,abs_of_pos (mul_pos (by norm_num) r.real_pos)]
    exact s
  have b : |(p.q:ℝ)*r.signed z| < 1 := by
    rw [abs_mul,abs_of_pos p.real_pos]
    exact t
  obtain ⟨u,v⟩ := abs_lt.mp a
  obtain ⟨w,k⟩ := abs_lt.mp b
  have j : -2 < p.det r ∧ p.det r < 2 := by
    exact_mod_cast (show (-2:ℝ)<p.det r ∧ (p.det r:ℝ)<2 from
      ⟨by linarith only [f,u,k],by linarith only [f,v,w]⟩)
  rcases (show p.det r=1 ∨ p.det r= -1 by omega) with l|l
  · left
    rw [l,Int.cast_one] at f
    refine ⟨l,?_,?_⟩
    · exact pos_of_mul_pos_right (by linarith only [f,w] :
        0<2*(r.q:ℝ)*p.signed y) (by have := r.real_pos;positivity)
    · apply (mul_lt_mul_iff_right₀ p.real_pos).mp
      linarith only [f,v]
  · right
    rw [l,Int.cast_neg,Int.cast_one] at f
    refine ⟨l,?_,?_⟩
    · apply (mul_lt_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<2) r.real_pos)).mp
      linarith only [f,k]
    · exact pos_of_mul_pos_right (by linarith only [f,u] :
        0<(p.q:ℝ)*r.signed z) p.real_pos.le

theorem Oriented.balance (g : Oriented p r y z) (e : z=2*y) :
    2*(r.q:ℝ)*p.err y+p.q*r.err z=1 := by
  have f := p.identity r y
  rw [← e] at f
  unfold Point.err
  rcases g with ⟨l,u,v⟩|⟨l,u,v⟩
  · rw [l,Int.cast_one] at f
    rw [abs_of_pos u,abs_of_neg v]
    linarith only [f]
  · rw [l,Int.cast_neg,Int.cast_one] at f
    rw [abs_of_neg u,abs_of_pos v]
    linarith only [f]

end Parity251
#print axioms Parity251.oriented_of_bounds
#print axioms Parity251.Oriented.balance
