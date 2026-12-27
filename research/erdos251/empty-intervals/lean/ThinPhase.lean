import PullMarker

/-!
The only possible contribution beyond the entropy estimate forces
a rational approximation at the true unedited origin. Every mask
is covered at once in this implication.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t m L U : ℕ} {A : Finset ℕ}

theorem close_from_hit (h : 64 ≤ t) (p : 2^(250*t) ≤ m) (u : m < 2^(251*t))
    (s : A ⊆ range (251*t)) (v : Hit (251*t) m A)
    (b : first (251*t) A ≤ 2^(57*t)) :
    ClosePoint classicalTotal t (first (251*t) A)
      (back (251*t) (node (251*t) A (251*t))) := by
  refine ⟨first_pos _ _,b,back_clear (node_first _ _ _),?_⟩
  let y := node (251*t) A (251*t)
  have a := abs_sub_le (T (251*t)) (reference (251*t)) y
  rw [abs_sub_comm (reference (251*t)) y] at a
  have l := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^(250*t))
  have e : (2:ℝ)^(250*t)*|T (251*t)-y| ≤ 1 := by
    have f : (2:ℝ)^(250*t)*|y-reference (251*t)| ≤ 1/8 := visible p u s v
    linarith only [f,l,unshifted h]
  have w : (2:ℝ)^(190*t) * first (251*t) A ≤ 2^(250*t) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast b : (first (251*t) A:ℝ) ≤ 2^(57*t)) (by positivity : (0:ℝ) ≤ 2^(190*t)))
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have a' := (mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans e
  rw [← back_difference, abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(251*t))] at a'
  rw [show 441*t=190*t+251*t by omega,pow_add]
  change (2:ℝ)^(190*t)*2^(251*t)*first (251*t) A*|classicalTotal-back (251*t) y| ≤ 1
  linarith only [a']

theorem all_estimate (h : 64 ≤ t) (w : good classicalTotal t) (p : 2^(250*t) ≤ L)
    (l : L ≤ U) (u : U < 2^(251*t)) (v : U ≤ 2*L) :
    (allHits (251*t) L U).card ≤ (3+5*(57*t+1)*(251*t+1))*2^(194*t) := by
  have a : allHits (251*t) L U ⊆ support (251*t) L U (awayMasks (251*t) (57*t)) := by
    intro m hm
    obtain ⟨i,j,A,s,g⟩ := support_iff.mp hm
    have b : 2^(57*t) < first (251*t) A := by
      by_contra! e
      exact w _ _ (close_from_hit h (p.trans i) (j.trans_lt u) (mem_powerset.mp s) g e)
    exact support_iff.mpr ⟨i,j,A,mem_filter.mpr ⟨s,b⟩,g⟩
  exact (card_le_card a).trans (ratio_support (lt_of_lt_of_le (by positivity) p) l u v)

theorem simultaneous_ranges (x : Irrational classicalTotal) (N : ℕ) :
    ∃ J ≥ N, ∀ t ≥ J, 3*t ≤ 4*J →
      ∀ L U : ℕ, 2^(250*t) ≤ L → L ≤ U → U < 2^(251*t) → U ≤ 2*L →
        (allHits (251*t) L U).card ≤ (3+5*(57*t+1)*(251*t+1))*2^(194*t) := by
  obtain ⟨J,p,f⟩ := good_run x (max N 64)
  exact ⟨J,by omega,fun t v q _ _ => all_estimate (by omega) (f t v q)⟩

end Interval251
#print axioms Interval251.close_from_hit
#print axioms Interval251.all_estimate
#print axioms Interval251.simultaneous_ranges
