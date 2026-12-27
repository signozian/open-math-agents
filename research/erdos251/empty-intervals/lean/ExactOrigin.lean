import FiniteBand

/-!
On the finite band, each multiple of any genuine denominator
gives an empty-mask hit. Conversely every empty-mask hit clears
the original series if its denominator is small enough.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {n t m d : ℕ}

theorem original_length (n : ℕ) :
    (2:ℝ)^(2*n)*(classicalTotal - refSum n) = T (2*n) := by
  have v := split_tail ∅ (2*n)
  rw [bare_value,bare_length,← refSum] at v
  rw [v,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)]

theorem exact_cost (h : 64 ≤ t) (v : atBand (251*t) m) :
    (m:ℝ)*|classicalTotal - refSum (251*t)| ≤ radius (251*t)/8 := by
  have l := mul_le_mul_of_nonneg_left (tail_finite h) (Nat.cast_nonneg (α:=ℝ) m)
  have a := congrArg abs (original_length (251*t))
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*(251*t))),
    abs_of_nonneg (tail_height _).1,show (2:ℝ)^(2*(251*t)) = 2^(251*t)*2^(251*t) by
      rw [← pow_add,two_mul]] at a
  have b := congrArg (fun x : ℝ => (m:ℝ)*x) a
  have r := congrArg (fun x : ℝ => 2^(251*t)*x) (radial (251*t))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^(251*t)*2^(251*t) by positivity)
  linarith only [l,b,r,v.1]

theorem exact_forced (h : 64 ≤ t) (v : atBand (251*t) m) (e : clears m classicalTotal) :
    Hit (251*t) m ∅ := by
  obtain ⟨z,r⟩ := e
  refine ⟨z,?_⟩
  rw [← r,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),abs_sub_comm]
  exact exact_cost h v

theorem empty_exact (h : 64 ≤ t) (v : atBand (251*t) m) (e : clears d classicalTotal)
    (p : 0 < d) (q : d ≤ 2^(251*t)) :
    Hit (251*t) m ∅ ↔ clears m classicalTotal := by
  refine ⟨?_,exact_forced h v⟩
  intro a
  have pos : 0 < m := lt_of_lt_of_le (by positivity) (v.large h)
  have b := sharp_error pos (v.small h).le a
  have z := (aim_cleared _ _).scale (hit_multiple pos (v.small h).le a)
  suffices classicalTotal = aim (251*t) ∅ by rwa [this]
  apply cleared_product e z p pos
  have c := abs_sub_le classicalTotal (refSum (251*t)) (aim (251*t) ∅)
  have l := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) m)
  change (m:ℝ)*|refSum (251*t)-aim (251*t) ∅| ≤ _ at b
  have u : (m:ℝ)*|classicalTotal-aim (251*t) ∅| ≤ radius (251*t)/4 := by
    linarith only [l,b,exact_cost h v]
  have w := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast q : (d:ℝ) ≤ 2^(251*t)) (radius_pos _).le).trans (radial _).le
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d),w]

end Interval251
#print axioms Interval251.original_length
#print axioms Interval251.exact_cost
#print axioms Interval251.exact_forced
#print axioms Interval251.empty_exact
