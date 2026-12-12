import Ramanujan

/-!
The square of a finite Ramanujan expansion with an exact center. The
test is evaluated by divisibility alone. Before centering, the normalized
square is nonnegative and equals one at primes beyond the cutoff.
-/

noncomputable section
namespace Spectrum251
open Finset ArithmeticFunction SquarefreeHarmonic396
open scoped ArithmeticFunction.Moebius

def coeff (d : ℕ) := (μ d:ℝ)/d

def wave (D n : ℕ) := ∑ d ∈ Ioc 0 D, coeff d*ram d n

def center (D : ℕ) := ∑ d ∈ Ioc 0 D, (coeff d)^2 * (d.totient:ℝ)

def modeSum (D n : ℕ) :=
  ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, coeff d*coeff e*pair d e n

def test (D n : ℕ) := modeSum D n / (mass D)^2

theorem square_weight (d : ℕ) :
    coeff d*(μ d:ℝ) = if Squarefree d then 1/(d:ℝ) else 0 := by
  rw [coeff,div_mul_eq_mul_div,← sq,← Int.cast_pow,moebius_sq]
  split_ifs <;> simp

theorem wave_prime (D n : ℕ) (hp : n.Prime) (big : D < n) :
    wave D n = mass D := by
  rw [wave,mass,Finset.sum_filter]
  apply sum_congr rfl
  intro d hd
  obtain ⟨pos,lim⟩ := mem_Ioc.mp hd
  rw [ram_prime d n pos hp (lim.trans_lt big),square_weight]

theorem center_le (D : ℕ) : center D ≤ mass D := by
  rw [center,mass,Finset.sum_filter]
  apply sum_le_sum
  intro d hd
  have pos : 0 < (d:ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
  have le : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  rw [← square_weight]
  apply (mul_le_mul_of_nonneg_left le (sq_nonneg (coeff d))).trans
  rw [sq,mul_assoc,coeff,div_mul_cancel₀ _ pos.ne']

theorem mode_formula (D n : ℕ) :
    modeSum D n = (wave D n)^2 - center D := by
  rw [modeSum,sq,wave,Finset.sum_mul,center,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have diag : (∑ e ∈ Ioc 0 D,
      coeff d*coeff e*(if d=e then (e.totient:ℝ) else 0)) =
        (coeff d)^2 * (d.totient:ℝ) := by
    rw [sum_eq_single_of_mem d hd]
    · simp [sq]
    · intro e _ ne
      simp [Ne.symm ne]
  rw [← diag,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rw [pair_formula d e n (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1]
  ring

theorem norm_bound (a : ℕ) (hp : 0 < a) :
    (a:ℝ)+1 ≤ mass (2^(8*a)) := by
  have x := dyadic_lower (8*a)
  push_cast at x
  have y := harmonic_le_mass (2^(8*a))
  have p : 1 ≤ (a:ℝ) := by exact_mod_cast hp
  linarith

theorem base_rate (a n : ℕ) (ha : 0 < a) :
    0 ≤ test (2^(8*a)) n + 1/((a:ℝ)+1) := by
  let D := 2^(8*a)
  have bound : (a:ℝ)+1 ≤ mass D := norm_bound a ha
  have pos : 0 < mass D := lt_of_lt_of_le (by positivity) bound
  change 0 ≤ test D n + _
  rw [test,mode_formula]
  have low : 1/mass D ≤ 1/((a:ℝ)+1) := one_div_le_one_div_of_le (by positivity) bound
  apply le_trans _ (add_le_add_right low _)
  field_simp
  linarith only [sq_nonneg (wave D n),center_le D]

theorem prime_rate (a n : ℕ) (ha : 0 < a) (hp : n.Prime) (big : 2^(8*a) < n) :
    1 ≤ test (2^(8*a)) n + 1/((a:ℝ)+1) := by
  let D := 2^(8*a)
  have bound : (a:ℝ)+1 ≤ mass D := norm_bound a ha
  have pos : 0 < mass D := lt_of_lt_of_le (by positivity) bound
  change 1 ≤ test D n + _
  rw [test,mode_formula,wave_prime D n hp big]
  have low : 1/mass D ≤ 1/((a:ℝ)+1) := one_div_le_one_div_of_le (by positivity) bound
  apply le_trans _ (add_le_add_right low _)
  field_simp
  linarith only [center_le D]

#print axioms Spectrum251.mode_formula
#print axioms Spectrum251.norm_bound
#print axioms Spectrum251.base_rate
#print axioms Spectrum251.prime_rate
end Spectrum251
