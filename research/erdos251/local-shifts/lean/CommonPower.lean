import PulseError

/-!
Two denominators can be much larger than the error precision.
Divide out their common power of two before comparing their centers.
-/
noncomputable section
namespace LocalShift251
open Remote251

variable {r w t v e f : ℕ} {z u : ℤ}

theorem Near.cross (a : Near r w e z) {k : ℕ} (b : k ≤ 2^(4*w)) (h : 0 < w) :
    (k:ℝ)*|(den r w e:ℝ)*classicalTotal-z| ≤ 1/4 := by
  have p : (k:ℝ) ≤ 2^(4*w) := by exact_mod_cast b
  have q : (2:ℝ)^(4*w+3) ≤ 2^(7*w) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at q
  have g := mul_le_mul_of_nonneg_right
      (show 8*(k:ℝ) ≤ 2^(7*w) by linarith only [p,q])
      (abs_nonneg ((den r w e:ℝ)*classicalTotal-z))
  unfold Near at a
  linarith only [g,a]

theorem relative_den (a : r < t) (b : w ≤ v) :
    (den t v f:ℝ) = (2:ℝ)^(r+w)*((2^(t+v-(r+w))*oddPart f:ℕ):ℝ) := by
  rw [den]
  push_cast
  rw [← mul_assoc,← pow_add,show r+w+(t+v-(r+w))=t+v by omega]

theorem lock {k l : ℕ} (a : Near r w e z) (b : Near t v f u)
    (p : 0 < w) (p' : 0 < v) (hi : k ≤ 2^(4*w)) (lo : l ≤ 2^(4*v))
    (g : (den t v f:ℝ)=2^(r+w)*(k:ℝ)) (h : (den r w e:ℝ)=2^(r+w)*(l:ℝ)) :
    (den t v f:ℝ)*z=(den r w e:ℝ)*u := by
  have s := a.cross hi p
  have y := b.cross lo p'
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← abs_mul,h] at s
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),← abs_mul,g] at y
  have big := (abs_sub _ _).trans (add_le_add s y)
  have bd : |(((k:ℤ)*z-(l:ℤ)*u:ℤ):ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp big).1,(abs_le.mp big).2]
  have same := sub_eq_zero.mp (Info251.cast_zero bd)
  have real : (k:ℝ)*z=(l:ℝ)*u := by exact_mod_cast same
  rw [g,h,mul_assoc,mul_assoc,real]

theorem overlap (a : Near r w e z) (b : Near t v f u)
    (p : 0 < w) (a₁ : r < t) (a₂ : t ≤ r+w) (b₁ : w ≤ v) (b₂ : v ≤ 2*w)
    (len : e ≤ w) (len' : f ≤ v) :
    (den t v f:ℝ)*z=(den r w e:ℝ)*u := by
  have k : 2^(t+v-(r+w))*oddPart f ≤ 2^(4*w) := by
    apply le_trans (Nat.mul_le_mul_left _ (show oddPart f ≤ 2^f from Nat.sub_le _ _))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l : oddPart e ≤ 2^(4*v) :=
    (show oddPart e ≤ 2^e from Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact lock a b p (by omega) k l (relative_den a₁ b₁) (by rw [den]; push_cast; rfl)

end LocalShift251
#print axioms LocalShift251.Near.cross
#print axioms LocalShift251.relative_den
#print axioms LocalShift251.lock
#print axioms LocalShift251.overlap
