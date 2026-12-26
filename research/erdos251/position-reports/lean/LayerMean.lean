import TensorNoise
import LayerEstimate

/-!
Expectations of individual layers in a finite product, with exact
factorization for all coordinates in a prescribed subset.
-/
noncomputable section
namespace Report251
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

theorem real_product (g : (i : ι) → T i → ℝ) (B : Finset ι) :
    avg (fun x : Row T => ∏ i ∈ B, g i (x i)) = ∏ i ∈ B, avg (g i) := by
  let h (i : ι) (v : T i) := if i ∈ B then g i v else 1
  have product (x : Row T) : ∏ i ∈ B, g i (x i) = tensor h x := by
    have e : ∏ i ∈ B, g i (x i) = ∏ i ∈ B, h i (x i) :=
      prod_congr rfl (fun _ hi => (if_pos hi).symm)
    rw [e,tensor]
    exact prod_subset (subset_univ B) (fun i _ hi => if_neg hi)
  have law : (∏ i ∈ B, avg (g i)) = ∏ i, avg (h i) := by
    have e : ∏ i ∈ B, avg (g i) = ∏ i ∈ B, avg (h i) := by
      apply prod_congr rfl
      intro i hi
      simp [h,hi]
    rw [e]
    apply prod_subset (subset_univ B)
    intro i _ hi
    simp [h,hi,avg_const]
  simp_rw [product,law]
  unfold avg tensor
  rw [prod_mul_distrib,Fintype.prod_sum]
  congr 1
  simp only [share,Row,Fintype.card_pi,Nat.cast_prod,prod_inv_distrib]

theorem layer_mean (g : (i : ι) → T i → ℝ) (S : Finset ι) (k : ℕ) :
    avg (fun x : Row T => layer S (fun i => g i (x i)) k) =
      layer S (fun i => avg (g i)) k := by
  have e : avg (fun x : Row T => layer S (fun i => g i (x i)) k) =
      ∑ B ∈ S.powersetCard k, avg (fun x : Row T => ∏ i ∈ B, g i (x i)) := by
    unfold avg layer
    rw [sum_comm,mul_sum]
  rw [e,layer]
  exact sum_congr rfl fun B _ => real_product g B

omit [∀ i, Nonempty (T i)] in
theorem complex_product (z : ℂ) (f : (i : ι) → T i → ℂ) :
    avg (fun x : Row T => (z * ∏ i, f i (x i)).re) =
      (z * ∏ i, expectC (f i)).re := by
  rw [← factorC,expectC,mul_left_comm z,Complex.re_ofReal_mul,mul_sum univ _ z,Complex.re_sum]
  rfl

end Report251
#print axioms Report251.real_product
#print axioms Report251.layer_mean
#print axioms Report251.complex_product
