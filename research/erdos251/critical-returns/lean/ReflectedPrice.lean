import UniqueMaximum

/-!
An upper approximating fraction gives a critical arc for the
reflected rotation. Reflection does not change the counts or the
side on which the least upper bound is attained.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

variable {u v : Col} {x r : ℝ} {M W H Q A : ℕ}

theorem reflected {y : ℝ} : inside (-y) r ↔ inside y r := by
  constructor
  · rintro ⟨z,k⟩
    exact ⟨-z,by rw [Int.cast_neg];rw [show y- -(z:ℝ) = -(-y-z) by ring,abs_neg];exact k⟩
  rintro ⟨z,k⟩
  exact ⟨-z,by rw [Int.cast_neg];rw [show -y- -(z:ℝ) = -(y-z) by ring,abs_neg];exact k⟩

theorem reflect_closed (x r : ℝ) (M : ℕ) : countZero (-x) r M = countZero x r M := by
  unfold countZero
  congr 1
  ext i
  rw [mem_filter,mem_filter,mul_neg,reflected]

theorem reflect_open (x r : ℝ) (M : ℕ) : openCount (-x) r M = openCount x r M := by
  unfold openCount
  congr 1
  ext i
  rw [mem_filter,mem_filter,strictHit,strictHit,mul_neg]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,k⟩
    exact ⟨-z,by rw [Int.cast_neg];rw [show i*x- -(z:ℝ) = -( -(i*x)-z) by ring,abs_neg];exact k⟩
  rintro ⟨z,k⟩
  exact ⟨-z,by rw [Int.cast_neg];rw [show -(i*x)- -(z:ℝ) = -(i*x-z) by ring,abs_neg];exact k⟩

def deficit (x : ℝ) (v : Col) := (v.1:ℝ)-v.2*x

theorem upper_price (f : Box x W H Q)
    (k : v.2*(W+H)<Q*v.1)
    (w : A*v.2*(Q*v.1-v.2*W)<Q) :
    0 < deficit x v ∧ (A:ℝ)*v.2*deficit x v < 1 := by
  have p : (0:ℝ)<Q := Nat.cast_pos.mpr f.1
  have t : (v.2:ℝ)*(W+H)<Q*(v.1:ℝ) := by exact_mod_cast k
  have a := mul_le_mul_of_nonneg_left f.2.2 (Nat.cast_nonneg (α:=ℝ) v.2)
  constructor
  · apply pos_of_mul_pos_right _ p.le
    unfold deficit
    linarith only [t,a]
  have b := (Nat.cast_lt (α:=ℝ)).mpr w
  have c : v.2*W ≤ Q*v.1 := (Nat.mul_le_mul_left _ (Nat.le_add_right W H)).trans k.le
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub c,Nat.cast_mul,Nat.cast_mul] at b
  have d : (Q:ℝ)*deficit x v ≤ Q*v.1-(v.2:ℝ)*W := by
    unfold deficit
    linarith only [mul_le_mul_of_nonneg_left f.2.1 (Nat.cast_nonneg (α:=ℝ) v.2)]
  apply lt_of_mul_lt_mul_left _ p.le
  rw [mul_left_comm,mul_one]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left d (by positivity)) b

end Return251
#print axioms Return251.reflected
#print axioms Return251.reflect_closed
#print axioms Return251.reflect_open
#print axioms Return251.upper_price
