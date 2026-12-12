import Periodic

/-!
Amplification on the circle. An exact alias estimate is possible even
on gaps crossing several full periods. In particular no exceptional-gap
error is multiplied by the length of its gap.
-/

noncomputable section
namespace Boolean251.Profile
variable (b : Profile)

theorem low_arc (x : ℝ) (lo : 0 ≤ x) (hi : 2*x < b.P) :
    b.primitive (2*x)-b.primitive x ≤ b.q*b.H*b.mark x-b.r*b.H+
      (b.r-b.c)*min x b.P+2 := by
  have sm : x < b.P := by linarith
  rw [primitive,primitive,mark,b.exact_residue _ lo sm,b.exact_residue _ (by linarith) hi,
    min_eq_left sm.le]
  unfold q
  split_ifs with hit
  · rw [mul_one,min_eq_left (show x ≤ b.H+1 by linarith)]
    by_cases first : 2*x ≤ b.H
    · have h := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr b.small)
      linarith only [h,min_le_left (2*x) (b.H+1)]
    · have h := mul_le_mul_of_nonneg_left (le_of_not_ge first)
        (show 0 ≤ 1+b.r by linarith only [b.pos])
      linarith only [h,min_le_right (2*x) (b.H+1)]
  · rw [mul_zero]
    have h := mul_le_mul_of_nonneg_left (le_of_not_gt hit) b.pos
    have low : b.H ≤ min x (b.H+1) := le_min (le_of_not_gt hit) (by linarith)
    linarith only [low,h,min_le_right (2*x) (b.H+1)]

theorem high_arc (x : ℝ) (lo : b.P ≤ 2*x) (hi : x < b.P) :
    b.primitive (2*x)-b.primitive x ≤ b.q*b.H*b.mark x-b.r*b.H+
      (b.r-b.c)*min x b.P+2 := by
  have xp : b.H+1 ≤ x := by linarith only [lo,b.sep,b.tall]
  have pos : 0 ≤ x := by linarith only [xp,b.hpos]
  have red : b.residue (2*x)=2*x-b.P := by
    rw [b.translated (2*x) (2*x-b.P) 1 (by push_cast;ring),
      b.exact_residue _ (by linarith) (by linarith)]
  rw [primitive,primitive,mark,b.exact_residue _ pos hi,red,min_eq_left hi.le,
    if_neg (by linarith only [xp] : ¬ x < b.H),mul_zero,min_eq_right xp]
  by_cases first : 2*x ≤ b.P+b.H
  · have h := mul_le_mul_of_nonneg_left first (show 0 ≤ 2-b.r by linarith only [b.small])
    linarith only [h,b.balance,b.ch,min_le_left (2*x-b.P) (b.H+1)]
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge first) b.pos
    linarith only [h,b.balance,b.ch,min_le_right (2*x-b.P) (b.H+1)]

theorem several (x : ℝ) (lo : b.P ≤ x) :
    b.primitive (2*x)-b.primitive x ≤ b.q*b.H*b.mark x-b.r*b.H+
      (b.r-b.c)*min x b.P+2 := by
  have pos : 0 ≤ b.q*b.H*b.mark x := by
    have a := b.qpos
    have c := b.hpos
    unfold mark
    split_ifs <;> positivity
  rw [min_eq_right lo]
  linarith only [b.balance,b.ch,pos,(b.primitive_range x).1,(b.primitive_range (2*x)).2]

theorem arc (x : ℝ) (lo : 0 ≤ x) :
    b.primitive (2*x)-b.primitive x ≤ b.q*b.H*b.mark x-b.r*b.H+
      (b.r-b.c)*min x b.P+2 := by
  rcases lt_or_ge x b.P with small|large
  · rcases lt_or_ge (2*x) b.P with low|high
    · exact b.low_arc _ lo low
    · exact b.high_arc _ high small
  · exact b.several _ large

#print axioms Boolean251.Profile.low_arc
#print axioms Boolean251.Profile.high_arc
#print axioms Boolean251.Profile.arc
end Boolean251.Profile
