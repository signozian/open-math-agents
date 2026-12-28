import DistantBound

/-!
An explicit cost on any increasing segment governed by one frame.
The distance between its first and last indices is logarithmic in
the size of the first labels.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def budget (n : ℕ) := 256*rise n*(256*cap n+32)*(256*cap (n+1)+32)

variable {n j : ℕ} {r s t u : Point} {F : Frame}

theorem duration (l : n+2 < j) (h : F.good ≠ 0)
    (x : F.on (refSum n) r.value) (y : F.on (refSum (n+1)) s.value)
    (z : F.on (refSum (n+2)) t.value) (w : F.on (refSum j) u.value)
    (a : r.value < s.value) (e : s.value < t.value) (b : t.value < u.value)
    (p : r.tracks n) (q : s.tracks (n+1)) (v : t.tracks (n+2)) (k : u.tracks j) :
    2^(j-n) ≤ budget n := by
  have hi : (2:ℝ)^(2*j-2*(n+2)) ≤ 4*rise n*((det r t:ℝ)*det s u) := by
    exact_mod_cast frame_demand l h x y z w a b
  have d := distant_bound (by omega : n ≤ n+2) p v
  rw [show n+2-n=2 by omega] at d
  have f := distant_bound (by omega : n+1 ≤ j) q k
  have g := f.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show j-(n+1) ≤ j-n by omega)) (by positivity))
  have c := mul_le_mul d g
    (by exact_mod_cast ((det_sign s u).mpr (e.trans b)).le : (0:ℝ) ≤ det s u)
    (by positivity)
  have m := hi.trans (mul_le_mul_of_nonneg_left c (by positivity))
  have eq : (16:ℝ)*2^(2*j-2*(n+2)) = 2^(j-n)*2^(j-n) := by
    rw [show (16:ℝ)=2^4 by norm_num,← pow_add,← pow_add,
      show 4+(2*j-2*(n+2))=j-n+(j-n) by omega]
  have z' : (2:ℝ)^(j-n) ≤ budget n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^(j-n) by positivity)
    rw [budget]
    push_cast
    linarith only [eq,m]
  exact_mod_cast z'

end Projective251
#print axioms Projective251.duration
