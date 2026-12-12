import SquareMass

/-!
Ramanujan sums as divisor tests. Double Moebius inversion diagonalizes
the product. The centering is explicit at every pair of moduli.
-/

noncomputable section
namespace Spectrum251
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def multiple (m n : ℕ) : ℝ := if m ∣ n then m else 0

def ram (d n : ℕ) :=
  ∑ x ∈ d.divisorsAntidiagonal, (μ x.1:ℝ)*multiple x.2 n

def pair (d e n : ℕ) :=
  ∑ x ∈ d.divisorsAntidiagonal, (μ x.1:ℝ)*
    ∑ y ∈ e.divisorsAntidiagonal, (μ y.1:ℝ)*
      (Nat.gcd x.2 y.2:ℝ)*(multiple (Nat.lcm x.2 y.2) n-1)

theorem ram_prime (d n : ℕ) (hd : 0 < d) (hp : n.Prime) (large : d < n) :
    ram d n = (μ d:ℝ) := by
  rw [ram, Nat.sum_divisorsAntidiagonal' (fun a b => (μ a:ℝ)*multiple b n)]
  have first : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩
  rw [sum_eq_single_of_mem 1 first]
  · simp [multiple]
  · intro j hj ne
    have nd : ¬ j ∣ n := by
      intro div
      have eq := (Nat.dvd_prime hp).mp div
      exact ne (eq.resolve_right (Nat.ne_of_lt ((Nat.le_of_dvd hd
        (Nat.dvd_of_mem_divisors hj)).trans_lt large)))
    simp [multiple,nd]

theorem common (a b : ℕ) (hb : 0 < b) :
    (∑ e ∈ b.divisors, if e ∣ a then (e.totient:ℝ) else 0) = Nat.gcd a b := by
  have eq : b.divisors.filter (fun e => e ∣ a) = (Nat.gcd a b).divisors := by
    have pos := Nat.gcd_pos_of_pos_right a hb
    ext x
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hb.ne',pos.ne',and_comm]
  rw [← sum_filter,eq,← Nat.cast_sum,Nat.sum_totient]

theorem invert_second (a e : ℕ) (he : 0 < e) :
    (∑ y ∈ e.divisorsAntidiagonal, (μ y.1:ℝ)*(Nat.gcd a y.2:ℝ)) =
      if e ∣ a then (e.totient:ℝ) else 0 := by
  exact (sum_eq_iff_sum_mul_moebius_eq
    (f:=fun i => if i ∣ a then (i.totient:ℝ) else 0)
    (g:=fun j => (Nat.gcd a j:ℝ))).mp (common a) e he

theorem diagonal (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑ x ∈ d.divisorsAntidiagonal, (μ x.1:ℝ)*
      ∑ y ∈ e.divisorsAntidiagonal, (μ y.1:ℝ)*(Nat.gcd x.2 y.2:ℝ)) =
      if d=e then (e.totient:ℝ) else 0 := by
  have sum (n : ℕ) (hn : 0 < n) :
      (∑ i ∈ n.divisors, if i=e then (e.totient:ℝ) else 0) =
      if e ∣ n then (e.totient:ℝ) else 0 := by
    rw [Finset.sum_ite_eq']
    simp [Nat.mem_divisors,hn.ne']
  simp_rw [invert_second _ e he]
  exact (sum_eq_iff_sum_mul_moebius_eq
    (f:=fun i => if i=e then (e.totient:ℝ) else 0)
    (g:=fun n => if e ∣ n then (e.totient:ℝ) else 0)).mp sum d hd

theorem multiple_product (a b n : ℕ) :
    multiple a n*multiple b n = (Nat.gcd a b:ℝ)*multiple (Nat.lcm a b) n := by
  simp only [multiple,Nat.lcm_dvd_iff]
  split_ifs <;> simp_all
  exact_mod_cast (Nat.gcd_mul_lcm a b).symm

theorem pair_formula (d e n : ℕ) (hd : 0 < d) (he : 0 < e) :
    pair d e n = ram d n * ram e n - if d=e then (e.totient:ℝ) else 0 := by
  rw [← diagonal d e hd he,ram,ram,Finset.sum_mul,← Finset.sum_sub_distrib,pair]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  linear_combination - (μ x.1:ℝ)*(μ y.1:ℝ)*multiple_product x.2 y.2 n

#print axioms Spectrum251.ram_prime
#print axioms Spectrum251.diagonal
#print axioms Spectrum251.pair_formula
end Spectrum251
