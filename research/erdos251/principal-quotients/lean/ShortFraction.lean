import SmallCombination

/-!
A unimodular pair with opposite errors certifies the whole
range of denominators below its second column.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

abbrev Col := ℕ × ℕ

def err (x : ℝ) (u : Col) := (u.2:ℝ)*x-u.1

def Unity (u v : Col) : Prop :=
  |(u.1:ℤ)*v.2-(v.1:ℤ)*u.2| = 1

def Straddle (x : ℝ) (u v : Col) : Prop :=
  err x u * err x v < 0 ∧ |err x v| < |err x u|

variable {x : ℝ} {u v : Col} {b : ℕ}

theorem Unity.best (h : Unity u v) (g : Straddle x u v)
    (p : 0 < b) (l : b < v.2) (z : ℤ) :
    |err x u| ≤ |(b:ℝ)*x-z| := by
  let r : ℤ := z*v.2-(v.1:ℤ)*b
  let s : ℤ := (u.1:ℤ)*b-z*u.2
  let d : ℤ := (u.1:ℤ)*v.2-(v.1:ℤ)*u.2
  have d1 : |(d:ℝ)|=1 := by exact_mod_cast (show |d|=1 from h)
  have e : |(r:ℝ)*u.2+(s:ℝ)*v.2|=b := by
    rw [show (r:ℝ)*u.2+(s:ℝ)*v.2=(d:ℝ)*b by dsimp [r,s,d];push_cast;ring,
      abs_mul,d1,one_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have f : |(r:ℝ)*err x u+(s:ℝ)*err x v|=|(b:ℝ)*x-z| := by
    rw [show (r:ℝ)*err x u+(s:ℝ)*err x v=(d:ℝ)*(b*x-z) by
          dsimp [r,s,d,err];push_cast;ring, abs_mul,d1,one_mul]
  rw [← f]
  exact combination (Nat.cast_nonneg _) (Nat.cast_pos.mpr (p.trans l)) g.1.le
    (by rw [e];exact_mod_cast p) (by rw [e];exact_mod_cast l)

theorem Unity.price (h : Unity u v) (g : Straddle x u v) (p : 0 < u.2) :
    1 < ((u.2:ℝ)+v.2)*|err x u| := by
  have e : |(u.2:ℝ)*err x v-(v.2:ℝ)*err x u|=1 := by
    rw [show (u.2:ℝ)*err x v-(v.2:ℝ)*err x u =
      (u.1:ℝ)*v.2-(v.1:ℝ)*u.2 by unfold err;ring]
    unfold Unity at h
    exact_mod_cast h
  have f := abs_sub ((u.2:ℝ)*err x v) ((v.2:ℝ)*err x u)
  rw [e,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u.2),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v.2)] at f
  rw [add_mul]
  exact lt_of_le_of_lt f (add_lt_add_left (mul_lt_mul_of_pos_left g.2
    (Nat.cast_pos.mpr p)) _)

end Principal251
#print axioms Principal251.Unity.best
#print axioms Principal251.Unity.price
