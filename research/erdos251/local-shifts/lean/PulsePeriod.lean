import IntegerRay

/-!
For a rational total the scalar condition has a fixed eventual
period in the number of omissions, uniform in the entire window.
-/
noncomputable section
namespace LocalShift251
open Filter Remote251 Zero251 Info251

variable {W : ℕ → ℕ}

theorem den_grid {r w D : ℕ} (red : Reduced D (T (r+w))) (e : ℕ) :
    (∃ z : ℤ, (den r w e:ℝ)*classicalTotal=z) ↔ (D:ℤ) ∣ 2^e-1 := by
  rw [← red.dvd_criterion]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z-(2^e-1)*(pre (r+w):ℤ),?_⟩
    rw [T,← classicalTotal_eq]
    push_cast
    rw [← h,den_cast]
    ring
  · rintro ⟨z,h⟩
    refine ⟨z+(2^e-1)*(pre (r+w):ℤ),?_⟩
    rw [T,← classicalTotal_eq] at h
    rw [den_cast]
    push_cast at h ⊢
    linarith only [h]

theorem Regular.period (h : Regular W) {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ j D : ℕ, q.den = 2^j*D ∧ Nat.Coprime 2 D ∧ 0 < D ∧
      ∀ᶠ r in atTop, ∀ e : ℕ, e ≤ W r → (Pulse r (W r) e ↔ (D:ℤ) ∣ 2^e-1) := by
  obtain ⟨j,D,f,od,red,_⟩ := stable_denominator eq
  refine ⟨j,D,f,od,(red j le_rfl).1,?_⟩
  filter_upwards [eventually_ge_atTop j,h.grows.eventually (eventually_ge_atTop (2*q.den)),
    h.near,h.certify] with r big width toNear ofExact e l
  rw [← den_grid (r:=r) (w:=W r) (red _ (by omega)) e]
  constructor
  · rintro ⟨z,hz⟩
    have b : 2*q.den < 2^(7*W r) := by
      have := Nat.lt_two_pow_self (n:=7*W r)
      omega
    exact ⟨z,Near.rigid eq b (toNear e l z hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,ofExact e l z hz⟩

theorem Regular.recurrence (h : Regular W) {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ r in atTop, e ≤ W r ∧ Pulse r (W r) e := by
  obtain ⟨j,D,_,od,dpos,per⟩ := h.period eq
  refine ⟨_,Nat.totient_pos.mpr dpos,?_⟩
  filter_upwards [h.grows.eventually (eventually_ge_atTop (Nat.totient D)),per]
    with r hr p
  refine ⟨hr,(p _ hr).mpr ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    Nat.modEq_iff_dvd.mp (Nat.ModEq.pow_totient od).symm

end LocalShift251
#print axioms LocalShift251.den_grid
#print axioms LocalShift251.Regular.period
#print axioms LocalShift251.Regular.recurrence
