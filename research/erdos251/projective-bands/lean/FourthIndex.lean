import SegmentWords

/-!
A common frame preserves cross ratios also at a distant fourth
index. Keep the first two short numerator differences separate
from the two long suffix words.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {x y z w a b c d : ℝ} {F : Frame}

theorem Frame.preserves (g : F.good ≠ 0) (s : F.on x a) (t : F.on y b)
    (u : F.on z c) (v : F.on w d) : sameRatio x y z w a b c d := by
  unfold sameRatio
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (regular g s) (regular g t)) (mul_ne_zero (regular g u) (regular g v)))
  calc
    _ = ((y-x)*F.lo a*F.lo b)*((w-z)*F.lo c*F.lo d)*((c-a)*(d-b)) := by ac_rfl
    _ = ((z-x)*F.lo a*F.lo c)*((w-y)*F.lo b*F.lo d)*((b-a)*(d-c)) := by
      rw [diff s t,diff u v,diff s u,diff t v]
      ac_rfl
    _ = _ := by ac_rfl

variable {n j : ℕ} {r s t u : Point}

theorem remote_eq (l : n+2 < j)
    (h : sameRatio (refSum n) (refSum (n+1)) (refSum (n+2)) (refSum j)
        r.value s.value t.value u.value) :
    4*(rise n:ℤ)*spanWord (n+2) j*(det r t*det s u) =
      spanWord n (n+2)*spanWord (n+1) j*(det r s*det t u) := by
  apply Int.cast_injective (α:=ℝ)
  rw [← short_word n]
  simp only [Int.cast_mul,Int.cast_ofNat,det_eval]
  rw [span_word (by omega),span_word (by omega),span_word (by omega),span_word (by omega)]
  rw [show (2:ℝ)^(2*(n+2))=4*2^(2*(n+1)) by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_add,show 2+2*(n+1)=2*(n+2) by omega]]
  unfold sameRatio at h
  have e := congrArg (fun x : ℝ =>
    (4:ℝ)*2^(2*(n+1))*2^(2*j)*r.q*s.q*t.q*u.q*x) h
  exact Eq.trans (by ring) (e.trans (by ring))

end Projective251
#print axioms Projective251.Frame.preserves
#print axioms Projective251.remote_eq
