import MaskCharacters

/-!
Two independent masks leave a coordinate outside their union
with the product of the corresponding omission probabilities.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bit (t : ℝ) (b : Bool) := if b then t else 1-t

def prob (t : ℝ) (A : Mask ι) := ∏ i, bit t (A i)

theorem bit_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (b : Bool) :
    0 ≤ bit t b := by
  obtain ⟨l,r⟩ := ht
  unfold bit
  split <;> linarith

omit [DecidableEq ι] in
theorem prob_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (A : Mask ι) :
    0 ≤ prob t A := prod_nonneg fun _ _ => bit_nonneg ht _

theorem prob_mass (t : ℝ) : (∑ A : Mask ι, prob t A) = 1 := by
  have e : ∑ b, bit t b = 1 := by simp [bit]
  rw [show (∑ A : Mask ι, prob t A) = ∏ _i : ι, ∑ b, bit t b from
    (Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ => bit t)).symm]
  simp only [e,prod_const_one]

theorem overlap_average (t u : ℝ) (d : ι → ℝ) :
    (∑ A : Mask ι, ∑ B : Mask ι, prob t A * prob u B * overlap d (both A B)) =
      ∏ i, (1-(1-t)*(1-u)*(1-d i)) := by
  let f (i : ι) (a b : Bool) := bit t a * bit u b *
    (if a || b then 1 else d i)
  have bsum (i : ι) : 1-(1-t)*(1-u)*(1-d i) = ∑ a, ∑ b, f i a b := by
    simp only [Fintype.sum_bool,f,bit]
    norm_num
    ring
  simp_rw [bsum]
  rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i a => ∑ b, f i a b)]
  apply sum_congr rfl
  intro A _
  rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => f i (A i) b)]
  apply sum_congr rfl
  intro B _
  simp only [f,prob,overlap,both,prod_mul_distrib]
  rfl

theorem overlap_decay (t u : ℝ) (d : ι → ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) (1/2)) (hu : u ∈ Set.Icc (0:ℝ) (1/2))
    (hd : ∀ i, d i ∈ Set.Icc (0:ℝ) 1) :
    (∑ A : Mask ι, ∑ B : Mask ι, prob t A * prob u B * overlap d (both A B)) ≤
      Real.exp (-(∑ i, (1-d i))/4) := by
  rw [overlap_average,← sum_neg_distrib,sum_div,Real.exp_sum]
  have g0 : 0 ≤ (1-t)*(1-u) := by
    exact mul_nonneg (by linarith [ht.2]) (by linarith [hu.2])
  have g1 : (1-t)*(1-u) ≤ 1 := by nlinarith [ht.1,hu.1,ht.2,hu.2]
  have g2 : 1/4 ≤ (1-t)*(1-u) := by nlinarith [ht.2,hu.2]
  apply prod_le_prod
  · intro i _
    nlinarith [(hd i).1,(hd i).2]
  · intro i _
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [(hd i).2]

end Report251
#print axioms Report251.prob_mass
#print axioms Report251.overlap_average
#print axioms Report251.overlap_decay
