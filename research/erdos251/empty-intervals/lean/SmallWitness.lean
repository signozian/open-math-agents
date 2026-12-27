import ErrorTransfer

/-!
A missing gap on an ordinary scale reveals a specific fraction
close to the original series. Any sufficiently close fraction
rules out a gap of its denominator length, on every scale.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t w m d : ℕ} {y : ℝ}

theorem close_cost (h : 64 ≤ t) (a : 32*|scaleError (251*t) y| ≤ T (2*(251*t))) :
    (2:ℝ)^(2*(251*t))*|y-refSum (251*t)| ≤ 9/8*reference (2*(251*t)) := by
  have z := abs_sub_le y classicalTotal (refSum (251*t))
  rw [abs_sub_comm y classicalTotal] at z
  have b := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 2^(2*(251*t)) by positivity)
  have c := congrArg abs (original_length (251*t))
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*(251*t))),
    abs_of_nonneg (tail_height _).1] at c
  rw [scaleError,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*(251*t)))] at a
  linarith only [a,b,c,finite_slack h,finite_one h]

theorem close_forced (h : 64 ≤ t) (v : atBand (251*t) m) (e : clears m y)
    (a : 32*|scaleError (251*t) y| ≤ T (2*(251*t))) : Hit (251*t) m ∅ := by
  obtain ⟨z,r⟩ := e
  refine ⟨z,?_⟩
  rw [← r,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),abs_sub_comm]
  change (m:ℝ)*|y-refSum (251*t)| ≤ _
  have l := mul_le_mul_of_nonneg_left (close_cost h a) (Nat.cast_nonneg (α:=ℝ) m)
  rw [show (2:ℝ)^(2*(251*t)) = 2^(251*t)*2^(251*t) by rw [← pow_add,two_mul]] at l
  have q := congrArg (fun x : ℝ => 2^(251*t)*x) (radial (251*t))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^(251*t)*2^(251*t) by positivity)
  linarith only [l,v.1,q]

theorem gap_avoids (h : 64 ≤ t) (v : Gap t w) (p : 0 < d)
    (s : d ≤ w) (e : clears d y) :
    T (2*(251*t)) < 32*|scaleError (251*t) y| := by
  obtain ⟨x,l,u,f⟩ := v
  by_contra! a
  obtain ⟨m,b,c⟩ := period_in_interval p x
  obtain ⟨i,j⟩ := mem_Ico.mp b
  exact f m (mem_Ico.mpr ⟨i,by omega⟩) ∅ (empty_subset _)
    (close_forced h (in_band h (by omega) (by omega)) (e.scale c) a)

theorem no_gap_witness (h : 64 ≤ t) (g : ¬exceptional t)
    (c : 2*w ≤ 2^(55*t)) (v : ¬ Gap t w) :
    first (251*t) ∅ ≤ w ∧
    |scaleError (251*t) (aim (251*t) ∅)| ≤ 3*T (2*(251*t)) := by
  refine ⟨le_of_not_gt (fun s => v (gap_lower h g c s)),?_⟩
  obtain ⟨x,u,z⟩ := clean_block h g
  by_contra! e
  have l := u.2
  apply v
  refine ⟨x,u.1,by omega,?_⟩
  intro m r A s b
  obtain ⟨i,j⟩ := mem_Ico.mp r
  have k : m ∈ Ico x (x+2^(55*t)) := mem_Ico.mpr ⟨i,by omega⟩
  rw [z m k A s b] at b
  exact e.not_ge (from_empty h (u.member h k) b)

end Interval251
#print axioms Interval251.close_cost
#print axioms Interval251.close_forced
#print axioms Interval251.gap_avoids
#print axioms Interval251.no_gap_witness
