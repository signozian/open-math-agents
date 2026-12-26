import MajorantTest
import PriceComparison

/-!
A pointwise certificate on finite lists of genuine consecutive primes.
Its open input is a strict comparison for each positive multiplier.
-/
noncomputable section
namespace Report251
open Finset Remote251 Phase251 Bridge251

structure RecordTest (d : ℕ) where
  ranks : Finset ℕ
  N : ℕ
  k : ℕ
  q : ℕ
  J : Finset ℕ
  base : ℕ → ℂ
  err : ℕ → ℕ → ℂ
  endRank : ∀ i ∈ ranks, i+k < N
  normBase : ∀ i ∈ ranks, ‖base i‖ = 1
  normFactor : ∀ i ∈ ranks, ∀ j, ‖1+err i j‖ = 1
  fold : ∀ i ∈ ranks, base i * (∏ j ∈ J, (1+err i j)) = phase d i k

namespace RecordTest
variable {d : ℕ}

def paid (s : RecordTest d) : ℝ :=
  (∑ i ∈ s.ranks, upper s.J s.q (s.base i) (s.err i)) +
    2 * Real.pi * rate d s.k * budget s.N

theorem necessary (s : RecordTest d) (ok : Grid d) : (s.ranks.card:ℝ) ≤ s.paid := by
  let A := 2 * Real.pi * rate d s.k
  have pos : 0 ≤ A := by unfold A rate; positivity
  have each (i : ℕ) (hi : i ∈ s.ranks) :
      1 ≤ upper s.J s.q (s.base i) (s.err i) + A * G (i+s.k) := by
    have t := (brackets s.J s.q _ _ (s.normBase i hi) (s.normFactor i hi)).1
    rw [s.fold i hi] at t
    have diff := (Complex.abs_re_le_norm _).trans (terminal_error d i s.k ok)
    rw [Complex.sub_re,Complex.one_re] at diff
    unfold A
    linarith only [t,(abs_le.mp diff).1]
  have few (j : ℕ) (_hj : j < s.N) :
      (s.ranks.filter (fun i => i+s.k = j)).card ≤ 1 := by
    have sub : s.ranks.filter (fun i => i+s.k = j) ⊆ {j-s.k} := by
      intro i h
      rw [mem_singleton]
      have := (mem_filter.mp h).2
      omega
    exact (card_le_card sub).trans_eq (card_singleton _)
  have charge := row_charge s.ranks s.N 1 (fun i => i+s.k) s.endRank few
  rw [Nat.cast_one,one_mul] at charge
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left charge pos) _)

end RecordTest

def ReportBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ s : RecordTest d, s.paid < s.ranks.card

theorem reports_pinned (input : ReportBound) : type_of% @Erdos251.erdos_251 := by
  have nonrat : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨s,small⟩ := input x.den x.den_pos
    apply small.not_ge
    apply s.necessary
    apply grid_of_integral x.den x.num
    rw [hx,Rat.cast_def]
    field_simp [show (x.den:ℝ) ≠ 0 by exact_mod_cast x.den_nz]
  change Irrational total
  rw [classicalTotal_eq] at nonrat
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast nonrat)

end Report251
#print axioms Report251.RecordTest.necessary
#print axioms Report251.reports_pinned
