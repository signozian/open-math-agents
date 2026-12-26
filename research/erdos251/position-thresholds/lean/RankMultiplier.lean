import Mathlib.Tactic

/-!
Choose a common multiplier for many ranks using the second and fourth
moments of a character sum. Here x represents its squared modulus.
-/
namespace Bridge251
open Finset
variable {ι κ : Type*}

theorem many (S : Finset ι) (x : ι → ℝ) (δ t : ℝ) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (low : δ + S.card*t ≤ ∑ i ∈ S, x i) :
    δ^2 ≤ (S.filter (fun i => t ≤ x i)).card * (∑ i ∈ S, (x i)^2) := by
  let E := S.filter (fun i => t ≤ x i)
  have side : (∑ i ∈ S, x i) ≤ ∑ i ∈ S, ((if t ≤ x i then x i else 0) + t) := by
    apply sum_le_sum
    intro i _
    split <;> linarith
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at side
  have h : δ ≤ ∑ i ∈ E, x i := le_of_add_le_add_right (low.trans side)
  have u : (∑ i ∈ E, x i)^2 ≤ E.card * ∑ i ∈ E, (x i)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) x
  refine (pow_le_pow_left₀ hd h 2).trans (u.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

private theorem boole {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [← sum_filter]
  simp

theorem common_multiplier (A : Finset ι) (S : Finset κ) (x : ι × κ → ℝ)
    (δ t : ℝ) (k : ℕ) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (low : δ + (A ×ˢ S).card*t ≤ ∑ i ∈ A ×ˢ S, x i)
    (high : ((A.card:ℝ)*k) * (∑ i ∈ A ×ˢ S, (x i)^2) < δ^2) :
    ∃ w ∈ A, k < (S.filter (fun j => t ≤ x (w,j))).card := by
  by_contra! bad
  have count : ((A ×ˢ S).filter (fun i => t ≤ x i)).card ≤ A.card*k := by
    calc
      _ = ∑ w ∈ A, (S.filter (fun j => t ≤ x (w,j))).card := by
        rw [boole (A ×ˢ S) (fun i => t ≤ x i),sum_product]
        exact sum_congr rfl (fun w _ => (boole S (fun j => t ≤ x (w,j))).symm)
      _ ≤ _ := by simpa using sum_le_sum bad
  exact high.not_ge ((many (A ×ˢ S) x δ t hd ht low).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)))

end Bridge251
#print axioms Bridge251.many
#print axioms Bridge251.common_multiplier
