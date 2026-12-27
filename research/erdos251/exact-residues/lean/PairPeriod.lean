import PairLock

/-!
The univariate signal has exactly the eventual periods of the odd
part of the denominator when the original sum is rational.
-/
noncomputable section
namespace Peak251
open Remote251 Zero251 Info251 Filter

theorem Close.rigid {q : ℚ} (eq : classicalTotal = (q:ℝ)) {e : ℕ} {z : ℤ}
    (b : 2*q.den < 2^(e^2)) (test : Close e z) :
    (factor e:ℝ)*classicalTotal = z := by
  have u : (q.den:ℝ)*classicalTotal = q.num := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  have w : (q.den:ℝ)*((factor e:ℝ)*classicalTotal-z) =
      (((factor e:ℤ)*q.num-q.den*z:ℤ):ℝ) := by
    push_cast
    rw [← u]
    ring
  have x : |(q.den:ℝ)*((factor e:ℝ)*classicalTotal-z)| < 1 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(e^2))
    have y := mul_le_mul_of_nonneg_left test (Nat.cast_nonneg (α:=ℝ) q.den)
    have hb : (2:ℝ)*q.den < 2^(e^2) := by exact_mod_cast b
    linarith only [hb,y]
  rw [w] at x
  rw [cast_zero x,Int.cast_zero] at w
  exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left
    (by exact_mod_cast q.den_nz))

theorem scale_criterion {D e : ℕ} (red : Reduced D (T (4*e)))
    {z : ℤ} (eq : (factor e:ℝ)*classicalTotal = z) :
    (D:ℤ) ∣ 2^e-1 := by
  rw [← red.dvd_criterion]
  refine ⟨z-(2^e-1)*(pre (4*e):ℤ),?_⟩
  rw [T,← classicalTotal_eq]
  push_cast
  rw [← eq,factor_real]
  ring

theorem scale_even {D e : ℕ} (p : 0 < e) (red : Reduced D (T (4*e-1)))
    (div : (D:ℤ) ∣ 2^e-1) : ∃ z : ℤ, Even z ∧ (factor e:ℝ)*classicalTotal = z := by
  obtain ⟨z,hz⟩ := (red.dvd_criterion _).mpr div
  let v : ℤ := z+(2^e-1)*(pre (4*e-1):ℤ)
  refine ⟨v+v,⟨v,rfl⟩,?_⟩
  have pow : (2:ℝ)^(4*e) = 2*2^(4*e-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [T,← classicalTotal_eq] at hz
  rw [factor_real,pow]
  unfold v
  push_cast at hz ⊢
  linarith only [hz]

theorem signal_period {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ j D : ℕ, q.den = 2^j*D ∧ Nat.Coprime 2 D ∧ 0 < D ∧
      ∀ᶠ e in atTop, Signal e ↔ (D:ℤ) ∣ 2^e-1 := by
  obtain ⟨j,D,f,od,red,_⟩ := stable_denominator eq
  refine ⟨j,D,f,od,(red j le_rfl).1,?_⟩
  filter_upwards [eventually_gt_atTop (j+2*q.den),close_of_signal,signal_of_exact]
    with e big toNear ofExact
  constructor
  · rintro ⟨z,_,h⟩
    have l : 2*q.den < 2^(e^2) := by
      have := Nat.lt_two_pow_self (n:=e^2)
      nlinarith
    exact scale_criterion (red _ (by omega : j ≤ 4*e)) (Close.rigid eq l (toNear z h))
  · intro div
    obtain ⟨z,ev,r⟩ := scale_even (by omega) (red _ (by omega : j ≤ 4*e-1)) div
    exact ofExact z ev r

end Peak251
#print axioms Peak251.Close.rigid
#print axioms Peak251.scale_criterion
#print axioms Peak251.scale_even
#print axioms Peak251.signal_period
