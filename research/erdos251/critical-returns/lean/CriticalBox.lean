import FirstExcess

/-!
The radius may depend on the true step. Two integer endpoint
comparisons ensure that it stays positive and narrow throughout
the interval of possible values.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {x : ℝ} {W H Q : ℕ} {u v : Col}

theorem primitive (h : Unity u v) :
    ∃ a c : ℤ, (v.2:ℤ)*c-(v.1:ℤ)*a=1 := by
  unfold Unity at h
  rcases le_total 0 ((u.1:ℤ)*v.2-(v.1:ℤ)*u.2) with p|p
  · rw [abs_of_nonneg p] at h
    exact ⟨u.2,u.1,by rw [mul_comm (v.2:ℤ)];exact h⟩
  rw [abs_of_nonpos p] at h
  exact ⟨-(u.2:ℤ),-(u.1:ℤ),by linarith only [h]⟩

theorem from_signs (p : 0 < v.2) (c : Unity u v)
    (l : 0 < err x v) (k : 2*(v.2:ℝ)*err x v < 1) :
    Critical x (err x v) v.1 v.2 := by
  exact ⟨p,l,k,by rw [Int.cast_natCast];rfl,primitive c⟩

theorem box_signs (b : Box x W H Q) (p : 0 < v.2) (c : Unity u v)
    (l : Q*v.1 < W*v.2)
    (t : 2*v.2*v.2*(W+H)<Q+2*v.2*Q*v.1) :
    Critical x (err x v) v.1 v.2 := by
  have y := (Nat.cast_pos (α:=ℝ)).mpr b.1
  apply from_signs p c
  · have g : (Q:ℝ)*v.1 < (W:ℝ)*v.2 := by exact_mod_cast l
    have s := mul_le_mul_of_nonneg_right b.2.1 (Nat.cast_nonneg (α:=ℝ) v.2)
    apply pos_of_mul_pos_right _ y.le
    unfold err
    linarith only [g,s]
  have w : 2*(v.2:ℝ)*v.2*(W+H) < (Q:ℝ)+2*(v.2:ℝ)*(Q:ℝ)*v.1 := by exact_mod_cast t
  have u := mul_le_mul_of_nonneg_left b.2.2
    (show (0:ℝ)≤2*(v.2:ℝ)*v.2 by positivity)
  apply lt_of_mul_lt_mul_left _ y.le
  unfold err
  linarith only [w,u]

end Return251
#print axioms Return251.primitive
#print axioms Return251.from_signs
#print axioms Return251.box_signs
