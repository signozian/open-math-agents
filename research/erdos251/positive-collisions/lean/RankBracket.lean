import ObservedWords

/-!
An elementary bracket on the ranks from the magnitudes of the two
prime labels. No table of the prime-counting function is assumed.
-/
noncomputable section
namespace Collision251
open Finset Nat Remote251

theorem count_ceiling (a : ℕ) :
    a.primeCounting*50 ≤ 2*a+2^50*50 := by
  let small := (primesLE a).filter fun p => p ≤ 2^50
  have k : small.card ≤ 2^50 := by
    have f : small ⊆ Icc 1 (2^50) := by
      intro x hx
      obtain ⟨v,t⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_primesLE.mp v).2.one_le,t⟩
    simpa using card_le_card f
  let L := Real.log 2
  have l : 0 < L := Real.log_pos (by norm_num)
  have r : ∑ _p ∈ primesLE a, 50*L ≤ ∑ p ∈ primesLE a,
      (Real.log p + if p ≤ 2^50 then 50*L else 0) := by
    refine sum_le_sum fun p hp => ?_
    split_ifs with h
    · exact le_add_of_nonneg_left (Real.log_nonneg
        (by exact_mod_cast (mem_primesLE.mp hp).2.one_le))
    · have g := Real.log_le_log (show (0:ℝ)<2^50 by norm_num)
        (by exact_mod_cast le_of_not_ge h : (2:ℝ)^50 ≤ p)
      rw [Real.log_pow] at g
      rw [add_zero]
      exact_mod_cast g
  rw [sum_add_distrib,← Chebyshev.theta_eq_sum_primesLE_log,← sum_filter] at r
  simp only [sum_const,nsmul_eq_mul,primesLE_card_eq_primeCounting] at r
  have y := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg a)
  have eq : Real.log 4 = 2*L := by
    change _ = 2*Real.log 2
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [eq] at y
  have v : (small.card:ℝ) ≤ 2^50 := by exact_mod_cast k
  have bd : (a.primeCounting:ℝ)*50 ≤ 2*a+(2:ℝ)^50*50 := by
    apply le_of_mul_le_mul_right _ l
    change (a.primeCounting:ℝ)*(50*L) ≤ Chebyshev.theta a + small.card*(50*L) at r
    linarith only [r,y,mul_le_mul_of_nonneg_right v l.le]
  exact_mod_cast bd

def InBand (a : ℕ) : Prop := 10^18 ≤ p a ∧ p a ≤ 1000000046000000000

theorem InBand.rank {a : ℕ} (b : InBand a) :
    16000000000000000 ≤ a ∧ a ≤ 41125901746842624 := by
  have z := LocalShift251.lower_rank b.1
  have g := count_ceiling (p a)
  rw [show (p a).primeCounting=a+1 from Prior.pi_nth _] at g
  have := b.2
  norm_num at z g
  omega

end Collision251
#print axioms Collision251.count_ceiling
#print axioms Collision251.InBand.rank
