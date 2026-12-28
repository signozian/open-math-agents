import RateInterval

/-!
An integer-only comparison for digits of the ratio of the closed
maximum to the open supremum at an upper critical approximation.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x : ℝ} {u v : Col} {W H Q : ℕ}

theorem critical_upper (f : Box x W H Q)
    (p : 0 < v.2) (d : Unity v u) (k : v.2*(W+H)<Q*v.1)
    (w : 2*v.2*(Q*v.1-v.2*W)<Q) :
    Critical (-x) (deficit x v) (-(v.1:ℤ)) v.2 := by
  obtain ⟨a,b⟩ := upper_price f k w
  rw [Nat.cast_ofNat] at b
  refine ⟨p,a,b,?_,negative_primitive d⟩
  rw [Int.cast_neg,Int.cast_natCast,deficit]
  ring

theorem decimal_guard {C B R m t n : ℕ}
    (g : Critical (-x) (deficit x v) (-(v.1:ℤ)) v.2)
    (f : Box x W H Q) (s : LowPrice x C B) (p : 0 < m)
    (k : m+v.2 ≤ B) (w : Q=m*t)
    (d : v.2*(W+H)+t ≤ Q*v.1)
    (l : n*2*v.2*(Q*v.1-v.2*W) ≤ Q*R)
    (h : Q*R ≤ (n+1)*2*v.2*(Q*v.1-(v.2*(W+H)+t))) :
    ⌊(R:ℝ)*factor x (deficit x v) v.2⌋₊ = n := by
  obtain ⟨a,b⟩ := boxed_rate g f s p k w d
  exact factor_floor g.pos f.1 a b l h

theorem reflected_factor (g : Critical (-x) (deficit x v) (-(v.1:ℤ)) v.2) :
    Irrational x ↔ Irrational (factor x (deficit x v) v.2) := by
  have y := g.factor_iff
  rwa [irrational_neg_iff,factor,best_reflect,← factor] at y

end Return251
#print axioms Return251.critical_upper
#print axioms Return251.decimal_guard
#print axioms Return251.reflected_factor
