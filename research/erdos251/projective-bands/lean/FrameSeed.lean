import RatioFrame

/-!
Three ordered pairs on a rational grid determine an integral
fractional linear rule. Using a common denominator keeps the
argument independent of the choice of representatives.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def seed (m X Y Z A B C : ℤ) : Frame :=
  let u := (Y-X)*(C-A)
  let v := (Z-X)*(B-A)
  ⟨m*m*(u-v), m*(v*C-u*B), m*(Z*u-Y*v), Y*v*C-Z*u*B⟩

variable {x y z a b c : ℝ} {m : ℕ}

theorem make_frame (p : x < y) (q : y < z) (s : a < b) (t : b < c) (l : 0 < m)
    (cx : clears m x) (cy : clears m y) (cz : clears m z)
    (ca : clears m a) (cb : clears m b) (cc : clears m c) :
    ∃ F : Frame, F.good ≠ 0 ∧ F.on x a ∧ F.on y b ∧ F.on z c := by
  obtain ⟨X,hx⟩ := cx
  obtain ⟨Y,hy⟩ := cy
  obtain ⟨Z,hz⟩ := cz
  obtain ⟨A,ha⟩ := ca
  obtain ⟨B,hb⟩ := cb
  obtain ⟨C,hc⟩ := cc
  let F := seed m X Y Z A B C
  let U := (y-x)*(c-a)
  let V := (z-x)*(b-a)
  have lo (r : ℝ) : F.lo r = (m:ℝ)^4*(U*(r-b)-V*(r-c)) := by
    simp only [F,Frame.lo,seed]
    push_cast
    rw [← hx,← hy,← hz,← ha,← hb,← hc]
    unfold U V
    ring
  have hi (r : ℝ) : F.hi r = (m:ℝ)^4*(z*U*(r-b)-y*V*(r-c)) := by
    simp only [F,Frame.hi,seed]
    push_cast
    rw [← hx,← hy,← hz,← ha,← hb,← hc]
    unfold U V
    ring
  have ax : F.on x a := by rw [Frame.on,lo,hi];unfold U V;ring
  have by' : F.on y b := by rw [Frame.on,lo,hi];ring
  have cz' : F.on z c := by rw [Frame.on,lo,hi];ring
  refine ⟨F,?_,ax,by',cz'⟩
  have f : F.lo a ≠ 0 := by
    rw [lo,show U*(a-b)-V*(a-c) = (z-y)*(b-a)*(c-a) by unfold U V;ring]
    exact mul_ne_zero (by positivity)
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr q.ne') (sub_ne_zero.mpr s.ne'))
        (sub_ne_zero.mpr (s.trans t).ne'))
  have g : F.lo b ≠ 0 := by
    rw [lo,sub_self,mul_zero,zero_sub,mul_neg,neg_ne_zero]
    exact mul_ne_zero (by positivity) (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (p.trans q).ne') (sub_ne_zero.mpr s.ne'))
      (sub_ne_zero.mpr t.ne))
  exact left_ne_zero_of_mul (show F.good*(b-a) ≠ 0 by
    rw [← Frame.diff ax by']
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr p.ne') f) g)

end Projective251
#print axioms Projective251.make_frame
