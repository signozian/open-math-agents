import CubicSigns

/-!
The difference of the two keep potentials decreases through the
transition point. Its ratio to the omission potential increases
on the other side.
-/
noncomputable section
namespace Limit251
open Set

variable {x r : ℝ}

theorem invSqDer (c b : ℝ) (h : 0 < x+b) :
    HasDerivAt (fun y : ℝ => c/(y+b)^2) (-2*c/(x+b)^3) x := by
  have f := ((hasDerivAt_id' x).add_const b).pow 2
  have a := (hasDerivAt_const x c).div f (by change (x+b)^2 ≠ 0; positivity)
  simp only [Pi.div_def,Pi.pow_apply] at a
  apply a.congr_deriv
  norm_num
  field_simp

theorem leftSlope (p : 0 < r) (a : 1 ≤ x) :
    HasDerivAt (leftSide r) (-2*9/(x+2)^3 - -2*(9*r^2)/(x+2*r)^3) x :=
  (invSqDer 9 2 (by linarith)).sub (invSqDer (9*r^2) (2*r) (by linarith))

theorem rightSlope (p : 0 < r) (a : 1 ≤ x) :
    HasDerivAt (rightSide r)
    ((x+(4*r-1))/(2*r^2)*((3-4*r)/(x+2)^3-r^2*(1-2*r)/(x+2*r)^3)) x := by
  have t : 0 < x+2 := by linarith
  have u : 0 < x+2*r := by linarith
  have g := (((hasDerivAt_id' x).add_const (4*r-1)).pow 2).div_const (4*r^2)
  have f := (invSqDer 1 2 t).sub (invSqDer (r^2) (2*r) u)
  have h := g.mul f
  simp only [Pi.pow_apply,Pi.sub_apply] at h
  apply h.congr_deriv
  norm_num
  field_simp
  ring

theorem left_anti (p : 0 < r) (q : r < 1) : AntitoneOn (leftSide r) (Ici 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (1:ℝ))
    (fun x hx => (leftSlope p hx).continuousAt.continuousWithinAt)
    (fun x hx => (leftSlope p (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have a : 1 ≤ x := interior_subset hx
  have z : 0 < x := by linarith
  rw [sub_nonpos,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [lower_sign p q a]

theorem right_mono (p : 0 < r) (q : r < 1) : MonotoneOn (rightSide r) (Ici 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1:ℝ))
    (fun x hx => (rightSlope p hx).continuousAt.continuousWithinAt)
    (fun x hx => (rightSlope p (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have a : 1 ≤ x := interior_subset hx
  have z : 0 < x := by linarith
  apply mul_nonneg (div_nonneg (by linarith) (by positivity))
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  exact upper_sign p q a

end Limit251
#print axioms Limit251.left_anti
#print axioms Limit251.right_mono
