import Online

/-!
The centering in each test is exact over a complete period. Every
modulus comes from a pair of divisors, each bounded by the cutoff.
-/

noncomputable section
namespace Spectrum251
open Finset Nat
open scoped ArithmeticFunction.Moebius

theorem multiple_zero (m L : ℕ) (fits : m ∣ L) :
    (∑ i ∈ range L, (multiple m (i+1)-1)) = 0 := by
  have full : (∑ i ∈ range L, multiple m (i+1)) = (L:ℝ) := by
    rw [show (∑ i ∈ range L, multiple m (i+1)) =
          ∑ i ∈ (range L).filter (fun i => m ∣ i+1), (m:ℝ) by
           rw [sum_filter]; rfl]
    rw [sum_const,Nat.card_multiples,nsmul_eq_mul,← Nat.cast_mul,Nat.div_mul_cancel fits]
  rw [sum_sub_distrib,full,sum_const,card_range,nsmul_eq_mul,mul_one,sub_self]

theorem factor_small {D d : ℕ} (hd : d ∈ Ioc 0 D) {x : ℕ × ℕ}
    (hx : x ∈ d.divisorsAntidiagonal) : 0 < x.2 ∧ x.2 ≤ D := by
  have mem : x.2 ∈ d.divisors := by
    obtain ⟨eq,ne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.1,by rw [mul_comm];exact eq.symm⟩,ne⟩
  obtain ⟨dp,le⟩ := mem_Ioc.mp hd
  exact ⟨Nat.pos_of_mem_divisors mem,(Nat.le_of_dvd dp (Nat.dvd_of_mem_divisors mem)).trans le⟩

theorem modulus_control {D d e : ℕ} (hd : d ∈ Ioc 0 D) (he : e ∈ Ioc 0 D)
    {x y : ℕ × ℕ} (hx : x ∈ d.divisorsAntidiagonal) (hy : y ∈ e.divisorsAntidiagonal) :
    0 < Nat.lcm x.2 y.2 ∧ Nat.lcm x.2 y.2 ≤ D^2 ∧ Nat.lcm x.2 y.2 ∣ D.factorial := by
  obtain ⟨xp,xl⟩ := factor_small hd hx
  obtain ⟨yp,yl⟩ := factor_small he hy
  have bound : Nat.lcm x.2 y.2 ≤ x.2*y.2 :=
    Nat.le_of_dvd (mul_pos xp yp) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  rw [sq]
  exact ⟨Nat.lcm_pos xp yp,bound.trans (Nat.mul_le_mul xl yl),
    Nat.lcm_dvd (Nat.dvd_factorial xp xl) (Nat.dvd_factorial yp yl)⟩

theorem pair_zero {D d e : ℕ} (hd : d ∈ Ioc 0 D) (he : e ∈ Ioc 0 D) :
    (∑ i ∈ range D.factorial, pair d e (i+1)) = 0 := by
  unfold pair
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [← Finset.mul_sum,sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero ?_)
  intro y hy
  rw [← Finset.mul_sum,multiple_zero _ _ (modulus_control hd he hx hy).2.2,mul_zero]

theorem centered (D : ℕ) :
    (∑ i ∈ range D.factorial, test D (i+1)) = 0 := by
  unfold test modeSum
  rw [← Finset.sum_div,sum_comm]
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  apply sum_eq_zero
  intro d hd
  rw [sum_comm]
  apply sum_eq_zero
  intro e he
  rw [← Finset.mul_sum,pair_zero hd he,mul_zero]

theorem period (D n : ℕ) : test D (n+D.factorial) = test D n := by
  unfold test modeSum
  congr 1
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  congr 1
  unfold pair
  apply sum_congr rfl
  intro x hx
  congr 1
  apply sum_congr rfl
  intro y hy
  have dvd := (modulus_control hd he hx hy).2.2
  have eq : Nat.lcm x.2 y.2 ∣ n+D.factorial ↔ Nat.lcm x.2 y.2 ∣ n :=
    (Nat.dvd_add_iff_left dvd).symm
  unfold multiple
  split_ifs <;> first | rfl | tauto

#print axioms Spectrum251.modulus_control
#print axioms Spectrum251.centered
#print axioms Spectrum251.period
end Spectrum251
