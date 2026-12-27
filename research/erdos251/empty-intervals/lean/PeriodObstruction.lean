import FreeSubinterval
import MeanZeroCriterion

/-!
If a fixed denominator clears the infinite series, each sufficiently
long subinterval in the lower band already has an unedited hit.
This uses the exact dyadic tail bound and no measured data.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t a m d : ℕ}

theorem period_in_interval (p : 0 < d) (a : ℕ) :
    ∃ m ∈ Ico a (a+d), d ∣ m := by
  let m := d*(a/d)
  have l : m ≤ a := Nat.mul_div_le a d
  rcases eq_or_lt_of_le l with e|v
  · exact ⟨m,mem_Ico.mpr ⟨e.ge,by omega⟩,Nat.dvd_mul_right _ _⟩
  have z := Nat.lt_mul_div_succ a p
  rw [Nat.mul_succ] at z
  exact ⟨m+d,mem_Ico.mpr ⟨z.le,Nat.add_lt_add_right v _⟩,
    dvd_add (Nat.dvd_mul_right _ _) (dvd_refl d)⟩

theorem lower_band_cost (h : 64 ≤ t) (r : m ≤ 2*2^(250*t)) :
    8*m*cap (251*t) ≤ 2^(251*t) := by
  calc
    _ ≤ 8*(2*2^(250*t))*cap (251*t) := by gcongr
    _ = 2^(250*t)*(16*cap (251*t)) := by ring
    _ ≤ 2^(250*t)*2^t := Nat.mul_le_mul_left _ (growth h)
    _ = 2^(251*t) := by rw [← pow_add,show 250*t+t=251*t by omega]

theorem period_obstruction (h : 64 ≤ t) (p : 0 < d) (k : d ≤ 2^(55*t))
    (r : clears d classicalTotal) : ¬ Blank t := by
  rintro ⟨a,_,u,e⟩
  obtain ⟨m,l,w⟩ := period_in_interval p a
  obtain ⟨b,c⟩ := mem_Ico.mp l
  obtain ⟨z,y⟩ := r.scale w
  exact e m (mem_Ico.mpr ⟨b,by omega⟩) ∅ (empty_subset _)
    (forced_empty y (lower_band_cost h (by omega)))

theorem blank_irrational (h : ∀ N : ℕ, ∃ t ≥ N, Blank t) :
    Irrational classicalTotal := by
  by_contra rat
  obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
  have p := q.den_pos
  obtain ⟨t,u,v⟩ := h (max q.den 64)
  have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  have b : q.den ≤ 2^(55*t) :=
    (Nat.lt_two_pow_self (n:=q.den)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact period_obstruction (by omega) p b ⟨q.num,grid⟩ v

theorem blank_iff : Irrational classicalTotal ↔ ∀ N : ℕ, ∃ t ≥ N, Blank t := by
  refine ⟨fun h N => ?_,blank_irrational⟩
  obtain ⟨J,b,g⟩ := good_run h (max N 64)
  exact ⟨J,by omega,good_blank (by omega) (g J le_rfl (by omega))⟩

end Interval251
#print axioms Interval251.period_in_interval
#print axioms Interval251.lower_band_cost
#print axioms Interval251.period_obstruction
#print axioms Interval251.blank_irrational
#print axioms Interval251.blank_iff
