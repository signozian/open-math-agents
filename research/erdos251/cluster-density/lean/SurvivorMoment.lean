import EnergyBudget

/-!
A factorial-moment upper bound for all subsets yields the exponential
moment of the number of surviving labels. No independent-site hypothesis
is needed.
-/
noncomputable section
namespace Density251
open Finset Real

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]

theorem exponential_bound (μ : Ω → ℝ) (S : Ω → Finset ι) (a t : ℝ)
    (ha : 0 ≤ a) (ht : 0 ≤ t)
    (sub : ∀ J : Finset ι, (∑ x ∈ univ.filter (fun x => J ⊆ S x), μ x) ≤ a^J.card) :
    (∑ x, μ x * exp (t * (S x).card)) ≤ exp ((Fintype.card ι:ℝ) * a * (exp t - 1)) := by
  let z := exp t - 1
  have hz : 0 ≤ z := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  have expand (B : Finset ι) :
      exp (t*B.card) = ∑ J : Finset ι, if J ⊆ B then z^J.card else 0 := by
    have eq : univ.filter (fun J : Finset ι => J ⊆ B) = B.powerset := by ext; simp
    rw [← sum_filter,eq,mul_comm,exp_nat_mul]
    simpa only [prod_const,show 1+z = exp t by unfold z; ring] using
      (prod_one_add (f := fun _ : ι => z) B)
  have sumAll : (∑ J : Finset ι, a^J.card * z^J.card) = (1+a*z)^Fintype.card ι := by
    have power : (univ : Finset ι).powerset = univ := by ext; simp
    simpa only [prod_const,card_univ,power,mul_pow] using
      (prod_one_add (f := fun _ : ι => a*z) univ).symm
  calc
    _ = ∑ J : Finset ι, (∑ x ∈ univ.filter (fun x => J ⊆ S x), μ x) * z^J.card := by
      simp_rw [expand,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_mul,sum_filter]
      simp_rw [mul_ite,mul_zero]
    _ ≤ ∑ J : Finset ι, a^J.card * z^J.card :=
      sum_le_sum fun J _ => mul_le_mul_of_nonneg_right (sub J) (pow_nonneg hz _)
    _ ≤ _ := by
      rw [sumAll,mul_assoc,exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact (add_comm _ _).le.trans (add_one_le_exp _)

theorem disjoint_hits (p j : ℕ) (hp : 0 < p) :
    1 - (j:ℝ) / p ≤ (1 - 1/(p:ℝ))^j := by
  have h : (0:ℝ) < p := by exact_mod_cast hp
  have base : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr ((div_le_one h).mpr
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp.ne')))
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih base)
    have good : 0 ≤ (j:ℝ)/p * (1/p) := by positivity
    rw [add_div]
    linarith only [good]

end Density251
#print axioms Density251.exponential_bound
#print axioms Density251.disjoint_hits
