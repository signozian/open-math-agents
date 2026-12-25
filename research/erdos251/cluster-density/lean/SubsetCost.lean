import Mathlib.Tactic

/-!
Choose a subset without replacement. For an independent second choice,
a factor per common label has an explicitly bounded average. This is
the finite saving that removes the ambient interval length from the cost.
-/
namespace Density251
open Finset

theorem falling_ratio {k n : ℕ} (kn : k ≤ n) (j : ℕ) (jk : j ≤ k) :
    k.descFactorial j * n^j ≤ n.descFactorial j * k^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hk : j ≤ k := by omega
    have hn : j ≤ n := by omega
    have step : (k-j)*n ≤ (n-j)*k := by
      have e := Nat.mul_le_mul_left j kn
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm k]
      omega
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    calc
      _ = ((k-j)*n) * (k.descFactorial j * n^j) := by ring
      _ ≤ ((n-j)*k) * (n.descFactorial j * k^j) := Nat.mul_le_mul step (ih hk)
      _ = _ := by ring

theorem choose_ratio {k n j : ℕ} (kn : k ≤ n) (jk : j ≤ k) :
    (n-j).choose (k-j) * n^j ≤ n.choose k * k^j := by
  have h := falling_ratio kn j jk
  simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] at h
  have rat := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (jk.trans kn))
  calc
    _ = (n.choose k) * (k.choose j * n^j) := by
      rw [← mul_assoc,← Nat.choose_mul jk,mul_assoc]
    _ ≤ (n.choose k) * (n.choose j * k^j) := Nat.mul_le_mul_left _ rat
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι]

theorem subset_probability (A U : Finset ι) (k : ℕ) (kn : k ≤ U.card) (hn : 0 < U.card)
    (au : A ⊆ U) :
    (((U.powersetCard k).filter (A ⊆ ·)).card:ℝ) ≤
      U.card.choose k * ((k:ℝ) / U.card)^A.card := by
  by_cases hk : A.card ≤ k
  · rw [card_filter_powersetCard_subset A U k au hk,div_pow,← mul_div_assoc]
    have pos : (0:ℝ) < U.card := by exact_mod_cast hn
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast choose_ratio kn hk
  · have empty : (U.powersetCard k).filter (A ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S h
      obtain ⟨hs,sub⟩ := mem_filter.mp h
      exact hk ((card_le_card sub).trans (mem_powersetCard.mp hs).2.le)
    rw [empty,card_empty,Nat.cast_zero]
    positivity

theorem overlap (A U : Finset ι) (k : ℕ) (kn : k ≤ U.card) (hn : 0 < U.card)
    (au : A ⊆ U) (z : ℝ) (hz : 0 ≤ z) :
    (∑ S ∈ U.powersetCard k, (1+z)^(A ∩ S).card) ≤
      U.card.choose k * (1 + (k:ℝ)/U.card*z)^A.card := by
  have expansion (S : Finset ι) :
      (1+z)^(A ∩ S).card = ∑ B ∈ A.powerset, if B ⊆ S then z^B.card else 0 := by
    have eq : A.powerset.filter (· ⊆ S) = (A ∩ S).powerset := by
      ext B
      simp only [mem_filter,mem_powerset,subset_inter_iff]
    rw [← sum_filter,eq]
    simpa only [prod_const] using (prod_one_add (f := fun _ : ι => z) (A ∩ S))
  have all : (1+(k:ℝ)/U.card*z)^A.card =
      ∑ B ∈ A.powerset, ((k:ℝ)/U.card)^B.card * z^B.card := by
    simpa only [prod_const,mul_pow] using (prod_one_add (f := fun _ : ι => (k:ℝ)/U.card*z) A)
  simp_rw [expansion]
  rw [sum_comm,all,mul_sum]
  apply sum_le_sum
  intro B h
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (subset_probability B U k kn hn ((mem_powerset.mp h).trans au)) (pow_nonneg hz _)

end Density251
#print axioms Density251.choose_ratio
#print axioms Density251.overlap
