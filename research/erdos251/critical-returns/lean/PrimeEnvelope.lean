import EveryLength
import OpenSupremum

/-!
All positive radii have strict logarithmic bounds through the
certified lengths. The same estimates with a floor hold uniformly
over arbitrary lengths, including radius zero.
-/
noncomputable section
namespace Return251
open Finset Principal251
open Classical

open Remote251

set_option exponentiation.threshold 4194304
set_option maxRecDepth 8192

theorem standard_price : LowPrice classicalTotal 35 (2^40990) :=
  fun _ => closed_price

theorem pinned_price : LowPrice total 18 (2^40989) :=
  fun _ => closed_double

theorem standard_radii : AllRadii classicalTotal 35 (2^40990) ∧
    UniformRate classicalTotal 35 (2^40990) :=
  ⟨standard_price.frequencies (by decide),standard_price.uniform (by decide)⟩

theorem pinned_radii : AllRadii total 18 (2^40989) ∧ UniformRate total 18 (2^40989) :=
  ⟨pinned_price.frequencies (by decide),pinned_price.uniform (by decide)⟩

theorem sharp_standard : ¬AllRadii classicalTotal 34 (2^40990) := by
  obtain ⟨b,l,u,z,e⟩ := coefficient_fails
  rw [← price_iff _ _ (by decide : 4<34)]
  intro h
  have p : 0 < b := lt_of_lt_of_le (by positivity) l
  have k : b ≤ 2^40990 := (u.trans_le (Nat.pow_le_pow_right (by decide) (by decide))).le
  exact e.not_ge (h b p k z).le

theorem sharp_pinned : ¬AllRadii total 17 (2^40989) := by
  obtain ⟨b,l,u,z,e⟩ := double_fails
  rw [← price_iff _ _ (by decide : 4<17)]
  intro h
  have p : 0 < b := lt_of_lt_of_le (by positivity) l
  have k : b ≤ 2^40989 := (u.trans_le (Nat.pow_le_pow_right (by decide) (by decide))).le
  exact e.not_ge (h b p k z).le

theorem standard_large (s : StandardCheck) :
    AllRadii classicalTotal 35 (2^depth) ∧ UniformRate classicalTotal 35 (2^depth) := by
  have a : LowPrice classicalTotal 35 (2^depth) := fun _ p l => (standard_bounds s p l).1
  exact ⟨a.frequencies (by decide),a.uniform (by decide)⟩

theorem pinned_large (s : PinnedCheck) :
    AllRadii total 18 (2^depth) ∧ UniformRate total 18 (2^depth) := by
  have a : LowPrice total 18 (2^depth) := fun _ p l => (pinned_bounds s p l).1
  exact ⟨a.frequencies (by decide),a.uniform (by decide)⟩

end Return251
#print axioms Return251.standard_price
#print axioms Return251.pinned_price
#print axioms Return251.standard_radii
#print axioms Return251.pinned_radii
#print axioms Return251.sharp_standard
#print axioms Return251.sharp_pinned
#print axioms Return251.standard_large
#print axioms Return251.pinned_large
