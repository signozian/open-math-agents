import FourthIndex

/-!
At a distant fourth point the two terminal words differ by
a high power of two times a positive integer. The odd remaining
word can be cancelled without any loss in that power.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

theorem power_demand {a b u v : ℤ} {k : ℕ} (x : 0 < a) (y : 0 < b)
    (o : Odd a) (q : 0 < v) (h : a*u = (a+2^k*b)*v) : (2:ℤ)^k ≤ u := by
  have eq : a*(u-v) = 2^k*(b*v) := by linarith only [h]
  have p : 0 < u-v := pos_of_mul_pos_right
    (eq.symm ▸ (by positivity : (0:ℤ)<2^k*(b*v))) x.le
  have w := odd_cancel_power o (show (2:ℤ)^k ∣ a*(u-v) from ⟨_,eq⟩)
  exact (Int.le_of_dvd p w).trans (by omega)

variable {n j : ℕ} {r s t u : Point} {F : Frame}

theorem frame_demand (l : n+2 < j) (h : F.good ≠ 0)
    (x : F.on (refSum n) r.value) (y : F.on (refSum (n+1)) s.value)
    (z : F.on (refSum (n+2)) t.value) (w : F.on (refSum j) u.value)
    (a : r.value < s.value) (b : t.value < u.value) :
    (2:ℤ)^(2*j-2*(n+2)) ≤ 4*(rise n:ℤ)*(det r t*det s u) := by
  have k := remote_eq l (Frame.preserves h x y z w)
  have d := shifted_word (show n+1 ≤ n+2 by omega) l.le
  rw [d] at k
  have p := span_pos (by omega : n < n+2)
  have q := mul_pos ((det_sign r s).mpr a) ((det_sign t u).mpr b)
  apply power_demand (span_pos l) (span_pos (by omega : n+1 < n+2))
    (span_odd l) (mul_pos p q)
  linear_combination k

end Projective251
#print axioms Projective251.power_demand
#print axioms Projective251.frame_demand
