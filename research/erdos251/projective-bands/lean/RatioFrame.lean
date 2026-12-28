import FourRows

/-!
An integral fractional linear rule is kept in implicit form.
Three incidences and one exact cross ratio imply the fourth
incidence, without assuming the last denominator is nonzero.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

structure Frame where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ

def Frame.lo (F : Frame) (t : ℝ) := (F.A:ℝ)*t + F.B
def Frame.hi (F : Frame) (t : ℝ) := (F.C:ℝ)*t + F.D
def Frame.good (F : Frame) := (F.C:ℝ)*F.B - (F.A:ℝ)*F.D
def Frame.on (F : Frame) (x y : ℝ) : Prop := x*F.lo y = F.hi y

variable {x y z w a b c d : ℝ} {F : Frame}

theorem Frame.diff (s : F.on x a) (t : F.on y b) :
    (y-x)*F.lo a*F.lo b = F.good*(b-a) := by
  unfold Frame.on Frame.lo Frame.hi at s t
  unfold Frame.lo Frame.good
  linear_combination ((F.A:ℝ)*a+F.B)*t - ((F.A:ℝ)*b+F.B)*s

theorem Frame.regular (g : F.good ≠ 0) (s : F.on x a) : F.lo a ≠ 0 := by
  intro e
  have v : F.hi a = 0 := by rw [← s,e,mul_zero]
  apply g
  unfold Frame.good
  unfold Frame.lo at e
  unfold Frame.hi at v
  linear_combination (F.C:ℝ)*e - (F.A:ℝ)*v

theorem Frame.extend (g : F.good ≠ 0) (s : F.on x a) (t : F.on y b) (v : F.on z c)
    (p : a < b) (q : b < c) (r : sameRatio x y z w a b c d) :
    F.on w d := by
  have e : F.good*(b-a)*(c-a)*((w*F.lo c-F.hi c)*(d-b)-
        (w*F.lo b-F.hi b)*(d-c)) = 0 := by
    rw [← show z*F.lo c=F.hi c from v,← show y*F.lo b=F.hi b from t]
    unfold sameRatio at r
    linear_combination
      F.lo a*F.lo b*F.lo c*r -
      (c-a)*F.lo c*(w-z)*(d-b)*(diff s t) +
      (b-a)*F.lo b*(w-y)*(d-c)*(diff s v)
  have z' := mul_eq_zero.mp e
  have k := z'.resolve_left
    (mul_ne_zero (mul_ne_zero g (sub_ne_zero.mpr p.ne')) (sub_ne_zero.mpr (p.trans q).ne'))
  apply mul_left_cancel₀ (sub_ne_zero.mpr q.ne')
  unfold Frame.lo Frame.hi at k
  unfold Frame.lo Frame.hi
  linear_combination k

theorem sameRatio.positive (r : sameRatio x y z w a b c d)
    (s : x < y) (t : y < z) (v : z < w)
    (l : a ≤ b) (k : b < c) (h : c ≤ d) : a < b ∧ c < d := by
  have p := mul_pos (mul_pos (sub_pos.mpr s) (sub_pos.mpr v))
    (mul_pos (sub_pos.mpr (l.trans_lt k)) (sub_pos.mpr (k.trans_le h)))
  unfold sameRatio at r
  rw [r] at p
  have u := mul_pos_iff_of_pos_left
    (mul_pos (sub_pos.mpr (s.trans t)) (sub_pos.mpr (t.trans v))) |>.mp p
  exact ⟨sub_pos.mp (pos_of_mul_pos_left u (sub_nonneg.mpr h)),
    sub_pos.mp (pos_of_mul_pos_right u (sub_nonneg.mpr l))⟩

end Projective251
#print axioms Projective251.Frame.diff
#print axioms Projective251.Frame.regular
#print axioms Projective251.Frame.extend
#print axioms Projective251.sameRatio.positive
