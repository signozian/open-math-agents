import PeriodObstruction

/-!
Exact criteria at the original normalization. A single empty interval
along a cofinal subsequence suffices. The equivalent uniform version
gives the support estimate on many more multiplier intervals.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def Few (t : ℕ) : Prop := ∀ L U : ℕ,
  2^(250*t) ≤ L → L ≤ U → U < 2^(251*t) → U ≤ 2*L →
    (allHits (251*t) L U).card ≤ (3+5*(57*t+1)*(251*t+1))*2^(194*t)

def blankBands : Prop := ∀ N : ℕ, ∃ J ≥ N, ∀ t ≥ J, 3*t ≤ 4*J → Blank t ∧ Few t

theorem pinned_origin : (type_of% @Erdos251.erdos_251) ↔ Irrational classicalTotal := by
  change Irrational Remote251.total ↔ Irrational classicalTotal
  rw [classicalTotal_eq]
  constructor
  · intro h
    exact_mod_cast h.div_ratCast (q:=(2:ℚ)) (by norm_num)
  · intro h
    exact Irrational.of_div_ratCast (q:=(2:ℚ)) (by exact_mod_cast h)

theorem pinned_blank_iff :
    (type_of% @Erdos251.erdos_251) ↔ ∀ N : ℕ, ∃ t ≥ N, Blank t :=
  pinned_origin.trans blank_iff

theorem pinned_bands_iff : (type_of% @Erdos251.erdos_251) ↔ blankBands := by
  rw [pinned_origin]
  constructor
  · intro h N
    obtain ⟨J,b,g⟩ := good_run h (max N 64)
    refine ⟨J,by omega,?_⟩
    intro t l u
    have p : 64 ≤ t := by omega
    exact ⟨good_blank p (g t l u),fun _ _ => all_estimate p (g t l u)⟩
  intro h
  apply blank_irrational
  intro N
  obtain ⟨J,b,g⟩ := h N
  exact ⟨J,b,(g J le_rfl (by omega)).1⟩

end Interval251
#print axioms Interval251.pinned_origin
#print axioms Interval251.pinned_blank_iff
#print axioms Interval251.pinned_bands_iff
