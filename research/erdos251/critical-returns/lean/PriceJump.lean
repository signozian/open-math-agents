import ReflectedPrice

/-!
A positive reciprocal-product lower bound on a primitive upper
approximant gives a jump in the best frequency at its own radius.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

def Jump (x r : ℝ) (q A : ℕ) : Prop :=
  0 < r ∧ Profile x r q 1 ∧
    ∀ M : ℕ, 0 < M → (A:ℝ)*q*openCount x r M < 2*(M:ℝ)

variable {x r : ℝ} {u v : Col} {q A : ℕ} {p : ℤ}

theorem negative_primitive (h : Unity v u) :
    ∃ a c : ℤ, (v.2:ℤ)*c-(-(v.1:ℤ))*a=1 := by
  obtain ⟨a,c,b⟩ := primitive (u:=u) (v:=v) (by
    unfold Unity at h ⊢
    rw [show (u.1:ℤ)*v.2-(v.1:ℤ)*u.2 = -((v.1:ℤ)*u.2-(u.1:ℤ)*v.2) by ring,abs_neg,h])
  exact ⟨-a,c,by ring_nf at b ⊢;exact b⟩

theorem reflected_jump (g : Critical (-x) r p q)
    (a : 3 ≤ A) (w : (A:ℝ)*q*r < 1) : Jump x r q A := by
  have f := g.jump a w
  simp only [Profile,reflect_closed,reflect_open] at f
  exact ⟨g.active,f⟩

theorem jump_box {W H Q : ℕ} (f : Box x W H Q) (a : 3 ≤ A)
    (p : 0 < v.2) (t : Unity v u) (k : v.2*(W+H)<Q*v.1)
    (w : A*v.2*(Q*v.1-v.2*W)<Q) :
    Jump x (deficit x v) v.2 A := by
  obtain ⟨z,d⟩ := upper_price f k w
  have y : 2*(v.2:ℝ)*deficit x v < 1 := by
    have b : (2:ℝ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b (by positivity)) z.le) d
  have g : Critical (-x) (deficit x v) (-(v.1:ℤ)) v.2 := by
    refine ⟨p,z,y,?_,negative_primitive t⟩
    rw [Int.cast_neg,Int.cast_natCast,deficit]
    ring
  exact reflected_jump g a d

end Return251
#print axioms Return251.negative_primitive
#print axioms Return251.reflected_jump
#print axioms Return251.jump_box
