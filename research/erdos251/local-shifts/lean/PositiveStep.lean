import TailRanges

/-!
A single fixed positive number of consecutive deletions eventually
produces a strictly positive integer displacement at every rank,
provided the original sum is rational.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Erase251 Info251 Filter

theorem step_of_grid {r e : ℕ} (p : 0 < e)
    (grid : ∃ z : ℤ, (den r 0 e:ℝ)*classicalTotal=z) :
    ∃ u : ℕ, 0 < u ∧ T (r+e)-T r=(u:ℝ) := by
  obtain ⟨z,hz⟩ := grid
  let v : ℤ := z+pre r-pre (r+e)
  have eq : T (r+e)-T r=(v:ℝ) := by
    unfold v
    rw [T,T,← classicalTotal_eq]
    push_cast
    rw [← hz,den_cast,Nat.add_zero,pow_add]
    ring
  have pos : 0 < v := by
    have t := positive_difference (r:=r) p
    rw [eq] at t
    exact_mod_cast t
  exact ⟨v.toNat,by omega,by rw [eq]; exact_mod_cast (Int.toNat_of_nonneg pos.le).symm⟩

theorem positive_step {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ r : ℕ in atTop, ∃ u : ℕ, 0 < u ∧ T (r+e)-T r=(u:ℝ) := by
  obtain ⟨j,D,_,od,red,_⟩ := stable_denominator eq
  have p := Nat.totient_pos.mpr (red j le_rfl).1
  refine ⟨_,p,?_⟩
  filter_upwards [eventually_ge_atTop j] with r h
  apply step_of_grid p
  apply (den_grid (r:=r) (w:=0) (red r h) _).mpr
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    Nat.modEq_iff_dvd.mp (Nat.ModEq.pow_totient od).symm

end LocalShift251
#print axioms LocalShift251.step_of_grid
#print axioms LocalShift251.positive_step
