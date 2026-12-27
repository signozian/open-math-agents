import PrimeCeiling

/-!
Exceptional scales are strictly lacunary. There is at most one
in each interval [t, 7t/5]. In particular the sparse estimate
and the full fixed-width gap are available in each adjacent pair.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u : ℕ}

theorem terminal_ceiling (n : ℕ) : reference n ≤ (p (2*n):ℝ) := by
  have b (i : ℕ) (l : i ≤ 2*n) : walk ∅ (truncated ∅ (2*n)) i ≤ (p (2*n):ℝ) := by
    induction l using Nat.decreasingInduction with
    | self => rw [at_end];positivity
    | of_succ j hj ih =>
      have v : (p j:ℝ) ≤ p (2*n) := by exact_mod_cast p_strictMono.monotone hj.le
      simp only [walk,notMem_empty,if_false] at ih
      linarith only [ih,v]
  exact b n (by omega)

theorem height_change (h : 64 ≤ u) (r : 5*u ≤ 7*t) :
    T (2*(251*u)) ≤ 3024*T (2*(251*t)) := by
  have a := fourfold (show 2*(2*(251*u)) ≤ 4*(2*(251*t)) by omega)
  have v := sub_nonneg.mp (G_nonneg (2*(251*t)))
  linarith only [a,v,tail_finite h,terminal_ceiling (2*(251*u))]

theorem separated (h : 64 ≤ t) (l : t < u) (a : exceptional t) (b : exceptional u) :
    7*t < 5*u := by
  by_contra! r
  obtain ⟨_,y,x,c,_⟩ := a
  obtain ⟨_,z,v,_,d⟩ := b
  rw [← x.later (by omega) l.le r v] at d
  have e : 0 ≤ classicalTotal-y := by
    have p : 0 < scaleError (251*t) y := by linarith only [c,tail_two (2*(251*t))]
    exact nonneg_of_mul_nonneg_right p.le (by positivity : (0:ℝ)<2^(2*(251*t)))
  have k : (32768:ℝ)*2^(2*(251*t)) ≤ 2^(2*(251*u)) := by
    rw [show (32768:ℝ)=2^15 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have w := mul_le_mul_of_nonneg_right k e
  unfold scaleError at c d
  linarith only [c,d,w,height_change (by omega : 64 ≤ u) r,tail_two (2*(251*t))]

theorem adjacent (h : 64 ≤ t) : ¬exceptional t ∨ ¬exceptional (t+1) := by
  by_cases a : exceptional t
  · exact Or.inr fun b => by have := separated h (Nat.lt_succ_self t) a b;omega
  exact Or.inl a

end Interval251
#print axioms Interval251.terminal_ceiling
#print axioms Interval251.height_change
#print axioms Interval251.separated
#print axioms Interval251.adjacent
