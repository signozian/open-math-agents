import MaskBernoulli

/-!
Averaging a product test over a Bernoulli mask is polynomial in the
retention rate, of degree at most the number of inspected letters.
-/
noncomputable section
namespace Report251
open Finset Polynomial
variable {ι : Type*} {T : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def tensor (f : (i : ι) → T i → ℝ) (x : Row T) := ∏ i, f i (x i)

def noise (t : ℝ) (f : Row T → ℝ) (x : Row T) :=
  ∑ A : Mask ι, prob t A * keep A f x

theorem keep_tensor (A : Mask ι) (f : (i : ι) → T i → ℝ) (x : Row T) :
    keep A (tensor f) x = ∏ i, if A i then f i (x i) else avg (f i) := by
  let g (i : ι) (z : T i) := f i (if A i then x i else z)
  have eq : keep A (tensor f) x = ∏ i, avg (g i) := by
    change share (Row T)*(∑ y : Row T, ∏ i, g i (y i)) = _
    simp only [avg,prod_mul_distrib,Fintype.prod_sum]
    congr 1
    simp only [share,Row,Fintype.card_pi,Nat.cast_prod,prod_inv_distrib]
  rw [eq]
  apply prod_congr rfl
  intro i _
  cases e : A i <;> simp [g,e,avg_const]

theorem noise_tensor (t : ℝ) (f : (i : ι) → T i → ℝ) (x : Row T) :
    noise t (tensor f) x = ∏ i, (t*f i (x i) + (1-t)*avg (f i)) := by
  let g (i : ι) (b : Bool) := bit t b * (if b then f i (x i) else avg (f i))
  have eq (i : ι) : t*f i (x i)+(1-t)*avg (f i) = ∑ b, g i b := by
    rw [Fintype.sum_bool]
    rfl
  simp_rw [eq]
  rw [Fintype.prod_sum g,noise]
  apply sum_congr rfl
  intro A _
  rw [keep_tensor]
  simp only [g,prob,prod_mul_distrib]

theorem degree_test (f : (i : ι) → T i → ℝ) (x : Row T) (B : Finset ι)
    (inactive : ∀ i, i ∉ B → ∀ z, f i z = 1) :
    ∃ p : ℝ[X], p.natDegree ≤ B.card ∧
      (∀ t : ℝ, p.eval t = noise t (tensor f) x) ∧ p.eval 1 = tensor f x := by
  let g (i : ι) : ℝ[X] := X * C (f i (x i)) + (1-X)*C (avg (f i))
  have high (i : ι) : (g i).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · apply natDegree_mul_le.trans
      rw [natDegree_C,Nat.add_zero]
      exact (natDegree_sub_le _ _).trans (by simp)
  have vals (t : ℝ) : eval t (∏ i ∈ B, g i) = noise t (tensor f) x := by
    rw [eval_prod,noise_tensor]
    simp only [g,eval_add,eval_sub,eval_one,eval_mul,eval_X,eval_C]
    apply prod_subset (subset_univ B)
    intro i _ hi
    have e : f i = fun _ => 1 := funext (inactive i hi)
    rw [e,avg_const]
    ring
  refine ⟨_,(natDegree_prod_le B g).trans ?_,vals,?_⟩
  · simpa using sum_le_sum (s := B) (fun i _ => high i)
  · simp [vals,noise_tensor,tensor]

end Report251
#print axioms Report251.keep_tensor
#print axioms Report251.noise_tensor
#print axioms Report251.degree_test
