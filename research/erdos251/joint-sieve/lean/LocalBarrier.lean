import JointTable
import LiftHeights

/-!
A signed test can depend on the entire tuple, with a different permitted
weight for each tuple. A positive expected score has a positive witness
whose entire list of half-gaps admits the prescribed local lifts.
-/
noncomputable section
namespace Joint251
open Finset
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def liftable (R : ℕ) (g : ℕ → ℤ) (m : ℕ) :=
  ∀ d a M A B : ℤ, 0 < d → 0 < M → d ≤ A → A + M*2^R ≤ B →
    (∀ i < m, d ≤ d*g i ∧ d*g i < B) →
      ∃ b : ℤ, b ≡ a [ZMOD M] ∧ A ≤ liftPath d g b m ∧
        liftPath d g b m < A + M*2^m ∧ ∀ i ≤ m, d ≤ liftPath d g b i ∧ liftPath d g b i < B

def score (q : ℕ) (f : Finset ι → Ω → ℝ) (T : Finset ι) (x : Ω) :=
  ∑ J ∈ univ.filter (fun J : Finset ι => J.card ≤ q), if J ⊆ T then f J x else 0

theorem score_sum (q : ℕ) (f : Finset ι → Ω → ℝ) (D : Finset ι → Ω → ℝ) :
    (∑ J ∈ univ.filter (fun J : Finset ι => J.card ≤ q), joint J (fun T => mass (D T) (f J))) =
      ∑ T, ∑ x, D T x * score q f T x := by
  have rewriteJoint (J : Finset ι) : joint J (fun T => mass (D T) (f J)) =
      ∑ T, if J ⊆ T then mass (D T) (f J) else 0 := by rw [joint,sum_filter]
  simp_rw [rewriteJoint]
  simp only [mass, score, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  by_cases k : J ⊆ T <;> simp [k]

theorem local_barrier {r R : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (ht1 : t ≤ 1)
    (gate : (1+t)*(r+2*l*t) ≤ 2*t*R) (qr : r+1 ≤ R)
    (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Finset ι → Ω → Prop) (nested : ∀ S U, S ⊆ U → ∀ x, C U x → C S x)
    (D : Finset ι → Ω → ℝ) (pos : ∀ T x, 0 ≤ D T x)
    (support : ∀ T x, ¬ C T x → D T x = 0)
    (norm : (∑ T, ∑ x, D T x) = 1)
    (insert_bound : ∀ U, ∀ f ∈ V, (∀ x, C U x → 0 ≤ f x) →
       (∑ T ∈ above U (U.card+1), mass (D T) f) ≤ l * mass (D U) f)
    (f : Finset ι → Ω → ℝ) (ok : ∀ J : Finset ι, J.card ≤ r+1 → f J ∈ V)
    (test : 0 < ∑ T, ∑ x, D T x * score (r+1) f T x) :
    ∃ T : Finset ι, ∃ x, C T x ∧ T.card ≤ R ∧ 0 < score (r+1) f T x ∧
      ∀ m ≤ T.card, ∀ g : ℕ → ℤ, liftable R g m := by
  obtain ⟨b,nn,sp,_,eq⟩ :=
    bounded_law hl ht ht1 gate qr V one C nested D pos support norm insert_bound
  have match_scores : (∑ T, ∑ x, b T x * score (r+1) f T x) =
      ∑ T, ∑ x, D T x * score (r+1) f T x := by
    rw [← score_sum,← score_sum]
    refine sum_congr rfl fun J h => ?_
    have hj := (mem_filter.mp h).2
    exact eq _ (ok J hj) _ hj
  rw [← match_scores] at test
  by_contra none
  apply test.not_ge
  apply sum_nonpos
  intro T _
  apply sum_nonpos
  intro x _
  by_cases h : b T x = 0
  · simp [h]
  obtain ⟨size,good⟩ := sp T x h
  refine mul_nonpos_of_nonneg_of_nonpos (nn T x) (le_of_not_gt fun scorepos => ?_)
  apply none
  refine ⟨T,x,good,size,scorepos,?_⟩
  intro m htm g d a M A B _ hm low high bounds
  have pow : (2:ℤ)^m ≤ 2^R := pow_le_pow_right₀ (by decide) (htm.trans size)
  exact simultaneous d g a M A B m hm low
    ((add_le_add_right (mul_le_mul_of_nonneg_left pow hm.le) A).trans high) bounds

end Joint251
#print axioms Joint251.local_barrier
