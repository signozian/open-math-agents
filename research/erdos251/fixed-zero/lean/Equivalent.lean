import OneEarly

/-!
Cofinal admissibility and the exact logical equivalence. The count
is at the fixed center zero and uses only one input origin.
-/
noncomputable section
namespace Zero251
open Finset Filter Remote251

theorem eventually_safe {d : ℕ} (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, Safe (128*t^4) (t^2) t d := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ)<2)
  have lim : Tendsto (fun t : ℕ => (16:ℝ)*d*100*258^2*((t:ℝ)^8/2^t))
      atTop (nhds 0) := by simpa only [mul_zero] using h.const_mul (16*(d:ℝ)*100*258^2)
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
    with t bound pos
  have t₁ : t ≤ t^4 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide)
  have t₂ : t^2 ≤ t^4 := Nat.pow_le_pow_right pos (by decide)
  have t₃ : 0 < t^2 := by positivity
  refine ⟨hd,t₃,pos,by omega,?_,by apply le_of_eq; ring⟩
  have cut : 2*(128*t^4)+2 ≤ 258*t^4 := by omega
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at bound
  have u : 16*d*100*258^2*t^8 ≤ 2^t := by exact_mod_cast bound.le
  unfold cap
  apply le_trans _ u
  have r := Nat.mul_le_mul_left (16*d*100) (Nat.pow_le_pow_left cut 2)
  nlinarith only [r]

theorem necessary (h : Irrational classicalTotal) : Deficit := by
  intro d hd
  obtain ⟨N,large⟩ := eventually_atTop.mp (eventually_small hd h)
  obtain ⟨t,l,s⟩ := ((eventually_ge_atTop (max N 1)).and (eventually_safe hd)).exists
  have t₁ : t ≤ t^4 := by
    have p : 0 < t := by omega
    simpa using Nat.pow_le_pow_right p (show 1 ≤ 4 by decide)
  exact ⟨_,_,_,s,large _ (by omega : N ≤ 128*t^4) _ _ s⟩

theorem zero_iff : Irrational classicalTotal ↔ Deficit := ⟨necessary,sufficient⟩

theorem pinned_iff : Irrational total ↔ Deficit := by
  refine ⟨fun h => necessary ?_,fun h => pinned h⟩
  rw [classicalTotal_eq]
  exact_mod_cast h.div_ratCast (q := (2:ℚ)) (by norm_num)

end Zero251
#print axioms Zero251.eventually_safe
#print axioms Zero251.zero_iff
#print axioms Zero251.pinned_iff
