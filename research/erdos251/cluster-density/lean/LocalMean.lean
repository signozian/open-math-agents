import LocalBarrier

/-!
Counting an extra mark raises the degree by at most one. Thus the
bounded law from the joint study bounds a weighted first moment even
if the weight depends on all the tested marks.
-/
noncomputable section
namespace Density251
open Finset Joint251
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]

def sized (D : Finset ι → Ω → ℝ) (T : Finset ι) (x : Ω) := T.card * D T x

theorem size_joint (J : Finset ι) (D : Finset ι → Ω → ℝ) (f : Ω → ℝ) :
    joint J (fun T => mass (sized D T) f) =
      ∑ i, joint (insert i J) (fun T => mass (D T) f) := by
  have step (T : Finset ι) : mass (sized D T) f =
      ∑ i : ι, if i ∈ T then mass (D T) f else 0 := by
    have eq : univ.filter (fun i => i ∈ T) = T := by ext; simp
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    simp only [mass,sized,mul_assoc,mul_sum]
  unfold joint
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext T
  simp only [mem_filter,insert_subset_iff]
  tauto

theorem local_mean {R r : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (ht1 : t ≤ 1)
    (gate : (1+t)*(r+2*l*t) ≤ 2*t*R) (qr : r+1 ≤ R)
    (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Finset ι → Ω → Prop) (nested : ∀ S U, S ⊆ U → ∀ x, C U x → C S x)
    (D : Finset ι → Ω → ℝ) (pos : ∀ T x, 0 ≤ D T x)
    (support : ∀ T x, ¬ C T x → D T x = 0)
    (norm : (∑ T, ∑ x, D T x) = 1)
    (insert_bound : ∀ U, ∀ f ∈ V, (∀ x, C U x → 0 ≤ f x) →
       (∑ T ∈ above U (U.card+1), mass (D T) f) ≤ l * mass (D U) f)
    (f : Finset ι → Ω → ℝ) (ok : ∀ J : Finset ι, J.card ≤ r → f J ∈ V)
    (good : ∀ T x, C T x → 0 ≤ score r f T x) :
    (∑ T, ∑ x, sized D T x * score r f T x) ≤
      R * ∑ T, ∑ x, D T x * score r f T x := by
  obtain ⟨b,nn,sp,_,eq⟩ :=
    bounded_law hl ht ht1 gate qr V one C nested D pos support norm insert_bound
  have mean : (∑ T, ∑ x, b T x * score r f T x) = ∑ T, ∑ x, D T x * score r f T x := by
    rw [← score_sum,← score_sum]
    refine sum_congr rfl fun J h => ?_
    have hj := (mem_filter.mp h).2
    exact eq _ (ok J hj) _ (Nat.le_succ_of_le hj)
  have count : (∑ T, ∑ x, sized b T x * score r f T x) =
      ∑ T, ∑ x, sized D T x * score r f T x := by
    rw [← score_sum,← score_sum]
    refine sum_congr rfl fun J h => ?_
    rw [size_joint,size_joint]
    have hj := (mem_filter.mp h).2
    refine sum_congr rfl fun i _ => eq _ (ok J hj) (insert i J) ?_
    exact (card_insert_le i J).trans (Nat.succ_le_succ hj)
  rw [← mean,← count,mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases z : b T x = 0
  · simp [sized,z]
  obtain ⟨le,hx⟩ := sp T x z
  rw [sized,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (mul_nonneg (nn T x) (good T x hx))

end Density251
#print axioms Density251.size_joint
#print axioms Density251.local_mean
