import OneQuotient
import ReciprocalSaw

/-!
The complete quotient at a regular pair is determined by the
ratio of its two errors. A unit determinant controls their scale.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def angle (x : ℝ) (U : Basis) := |err x U.2| / |err x U.1|

variable {u v : Col} {x y : ℝ} {j : ℕ}

theorem Straddle.left (h : Straddle x u v) : 0 < |err x u| :=
  lt_of_le_of_lt (abs_nonneg _) h.2

theorem Straddle.right (h : Straddle x u v) : 0 < |err x v| := by
  apply abs_pos.mpr
  intro t
  have a := h.1
  rw [t,mul_zero] at a
  exact (lt_irrefl _ a)

theorem Straddle.unit (h : Straddle x u v) : UnitStep (angle x (u,v)) :=
  ⟨div_pos h.right h.left,(div_lt_one h.left).mpr h.2⟩

theorem Straddle.scale (h : Straddle x u v) :
    angle x (u,v)*|err x u| = |err x v| := div_mul_cancel₀ _ h.left.ne'

theorem abs_difference (h : x*y < 0) (z : ℝ) (p : 0 ≤ z) :
    |y-z*x| = |y|+z*|x| := by
  rcases mul_neg_iff.mp h with ⟨s,t⟩|⟨s,t⟩
  · rw [abs_of_neg (sub_neg_of_lt (lt_of_lt_of_le t (mul_nonneg p s.le))),
      abs_of_neg t,abs_of_pos s]
    ring
  rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos p s.le) t)),
    abs_of_pos t,abs_of_neg s]
  ring

theorem reciprocal_angle (p : 1 ≤ j) (g : Straddle x v (advance u v j)) :
    1/angle x (u,v) = j+angle x (v,advance u v j) := by
  have f := abs_difference g.1 j (by positivity)
  have a : err x (advance u v j)-(j:ℝ)*err x v = err x u := by
    simp only [advance,err,Nat.cast_add,Nat.cast_mul]
    ring
  rw [a] at f
  have z := g.left
  simp only [angle,one_div,inv_div]
  rw [f,add_div,mul_div_cancel_right₀ _ z.ne',add_comm]

theorem Unity.scale_bound (h : Unity u v) (g : Straddle x u v) :
    (v.2:ℝ)*|err x u| ≤ 1 := by
  have e : |(u.2:ℝ)*err x v-(v.2:ℝ)*err x u|=1 := by
    rw [show (u.2:ℝ)*err x v-(v.2:ℝ)*err x u =
      (u.1:ℝ)*v.2-(v.1:ℝ)*u.2 by unfold err;ring]
    unfold Unity at h
    exact_mod_cast h
  have p : 0 ≤ (-((v.2:ℝ)*err x u))*((u.2:ℝ)*err x v) := by
    rw [show (-((v.2:ℝ)*err x u))*((u.2:ℝ)*err x v) =
        (v.2:ℝ)*u.2*(-(err x u * err x v)) by ring]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr g.1.le)
  have a := additive_size p
  rw [sq_le_sq,abs_neg,add_comm,← sub_eq_add_neg,e,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v.2)] at a
  exact a

end Principal251
#print axioms Principal251.Straddle.left
#print axioms Principal251.Straddle.right
#print axioms Principal251.Straddle.unit
#print axioms Principal251.Straddle.scale
#print axioms Principal251.abs_difference
#print axioms Principal251.reciprocal_angle
#print axioms Principal251.Unity.scale_bound
