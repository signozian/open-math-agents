import Mathlib.Tactic

/-!
Finite conversion of an excess in a weighted first moment to a lower
bound on the number of exceptional translations.
-/
namespace Exit251
open Finset
variable {ι : Type*}

theorem fourth (s E : Finset ι) (w Y : ι → ℝ) (he : E ⊆ s) :
    (∑ x ∈ E, w x * Y x)^4 ≤
      E.card * (∑ x ∈ s, (w x)^2)^2 * (∑ x ∈ s, (Y x)^4) := by
  have a := sum_mul_sq_le_sq_mul_sq E w Y
  have b := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun i => Y i ^ 2)
  have b' : (∑ x ∈ E, (Y x)^2)^2 ≤ E.card * ∑ x ∈ E, (Y x)^4 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
      ← pow_mul,show 2*2=4 by decide] using b
  have u : (∑ x ∈ E, w x^2) ≤ ∑ x ∈ s, w x^2 :=
    sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _)
  have v : (∑ x ∈ E, Y x^4) ≤ ∑ x ∈ s, Y x^4 :=
    sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
  have r := pow_le_pow_left₀ (by positivity) a 2
  rw [← pow_mul,show 2*2=4 by decide,mul_pow] at r
  refine r.trans ?_
  calc
    _ ≤ (∑ x ∈ s, w x^2)^2 * ((E.card:ℝ) * ∑ x ∈ s, Y x^4) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) u _) _ (by positivity) (by positivity)
      exact b'.trans (mul_le_mul_of_nonneg_left v (by positivity))
    _ = _ := by ring

theorem excess_to_count [DecidableEq ι] (s E : Finset ι) (w Y : ι → ℝ)
    (H D : ℝ) (he : E ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 0 ≤ H)
    (hd : 0 ≤ D) (small : ∀ i ∈ s, i ∉ E → Y i ≤ H)
    (gain : D + H * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * Y i) :
    D^4 ≤ E.card * (∑ x ∈ s, (w x)^2)^2 * (∑ x ∈ s, (Y x)^4) := by
  have a : (∑ i ∈ s, w i * Y i) ≤
      (∑ i ∈ s, (H * w i + if i ∈ E then w i * Y i else 0)) := by
    apply sum_le_sum
    intro i hi
    by_cases hin : i ∈ E
    · rw [if_pos hin]
      exact le_add_of_nonneg_left (mul_nonneg hp (hw i hi))
    · rw [if_neg hin,add_zero,mul_comm H]
      exact mul_le_mul_of_nonneg_left (small i hi hin) (hw i hi)
  rw [sum_add_distrib,← mul_sum,← sum_filter,
    show s.filter (fun x => x ∈ E) = E by ext; simp; exact fun h => he h] at a
  have u : D ≤ ∑ i ∈ E, w i * Y i := by linarith only [a,gain]
  exact (pow_le_pow_left₀ hd u _).trans (fourth s E w Y he)

end Exit251
#print axioms Exit251.fourth
#print axioms Exit251.excess_to_count
