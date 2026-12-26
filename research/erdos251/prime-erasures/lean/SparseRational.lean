import CommonDenominator
import CriticalRate

/-!
A subcritical schedule with a rational sum would resolve the pinned
problem in the affirmative. No such schedule is assumed to exist
in any of the unconditional mask counts.
-/
noncomputable section
namespace Erase251
open Remote251 Thin251 Finset Filter

def Light (s : Schedule) :=
  ∃ r : ℕ → ℕ, Window r ∧ ∃ ε : ℝ, 0 < ε ∧
    ∃ᶠ N : ℕ in atTop, (((mask s N).card:ℝ)+1)*r N ≤ (1-ε)*N

theorem size_allowance (s : Schedule) (N : ℕ) :
    ((mask s N).card:ℝ) ≤ allowance N := by
  have count : (mask s N).card ≤ N := by simpa using card_le_card (inside s N)
  have lower : ((mask s N).card:ℝ) ≤ p N := by
    exact_mod_cast count.trans (p_strictMono.id_le N)
  exact lower.trans ((sub_nonneg.mp (G_nonneg N)).trans (base_allowance N))

theorem dual_rate (s : Schedule) (h : Endless s) (hx : ¬Irrational (s.tail 0))
    (hs : ¬Irrational classicalTotal) {r : ℕ → ℕ} (hr : Window r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1-ε)*N < (((mask s N).card:ℝ)+1)*r N := by
  obtain ⟨d,hd,a,b,hx',hs'⟩ := common_den hx hs
  have pc : (0:ℝ) < 1+3*d := by positivity
  have sm := small_error hr (show (0:ℝ) < 1 by norm_num) (div_pos he pc)
  filter_upwards [sm] with N e
  rw [mul_one,div_lt_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    lt_div_iff₀ pc] at e
  have v := dual_finite s h hd hx' hs' N (r N)
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^(r N) by positivity)
  linarith only [v,e,size_allowance s N,show (0:ℝ) < 2^(r N) by positivity]

theorem one_irrational (s : Schedule) (h : Endless s) (l : Light s) :
    Irrational classicalTotal ∨ Irrational (s.tail 0) := by
  by_contra! rat
  obtain ⟨r,hr,ε,he,low⟩ := l
  obtain ⟨N,small,large⟩ := (low.and_eventually (dual_rate s h rat.2 rat.1 hr he)).exists
  exact large.not_ge small

theorem sparse_pinned (witness : ∃ s : Schedule,
    Endless s ∧ Light s ∧ ¬Irrational (s.tail 0)) : type_of% @Erdos251.erdos_251 := by
  obtain ⟨s,h,l,rat⟩ := witness
  have hi := (one_irrational s h l).resolve_right rat
  change Irrational total
  rw [classicalTotal_eq] at hi
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast hi)

end Erase251
#print axioms Erase251.dual_rate
#print axioms Erase251.one_irrational
#print axioms Erase251.sparse_pinned
