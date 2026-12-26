import ExactMarginal
import BucketLift
import AlignedScore

/-!
Two finite implications, one on each side of the observation threshold.
The test space and all weights are explicit inputs.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι : Type*} [Fintype ι]

def Path (y : ℕ → ℕ) (m A : ℕ) :=
  ∃ H : ℕ → ℕ, H m = A - y m ∧ (∀ i ≤ m, 0 < H i ∧ H i ≤ A) ∧
    ∀ i < m, 2*H i = H (i+1) + 2*(y (i+1) - y i)

theorem path_law (V : Submodule ℝ (ι → ℝ)) (u w : ι → ℝ) (m : ℕ)
    (y : ι → ℕ → ℕ) (A : ι → ℕ)
    (hu : ∑ i, u i = 1) (hw : ∀ i, 0 ≤ w i)
    (base : (fun _ => (1:ℝ)) ∈ V)
    (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ δ) (small : δ * C < 1)
    (mix : ∀ f ∈ V, |evaluate u f - evaluate w f| ≤ δ * cost u f)
    (rev : ∀ f ∈ V, cost u f ≤ C * cost w f)
    (inc : ∀ i, ∀ j < m, y i j < y i (j+1))
    (bucket : ∀ i, 0 < w i → y i m < A i ∧ 2^m ∣ A i + positions (y i) m) :
    ∃ v : ι → ℝ, (∑ i, v i) = 1 ∧ Matches V u v ∧
      ∀ i, 0 ≤ v i ∧ (0 < v i ↔ 0 < w i) ∧ (0 < v i → Path (y i) m (A i)) := by
  obtain ⟨v,hv,eq,ok⟩ := exact_marginal V u w hu hw base C δ hc hd small mix rev
  refine ⟨v,hv,eq,fun i => ⟨(ok i).1,(ok i).2.1,?_⟩⟩
  intro hi
  obtain ⟨last,test⟩ := bucket i ((ok i).2.1.mp hi)
  exact positive_lift _ _ _ (inc i) last test

theorem score_obstruction (V : Submodule ℝ (ι → ℝ)) (u v : ι → ℝ)
    (X Y F : ι → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1)
    (test : (fun i => score a (X i) (Y i)) ∈ V)
    (r t : ℝ) (hv : ∑ i, v i = 1) (pos : ∀ i, 0 ≤ v i)
    (good : ∀ i, 0 < v i → ‖X i‖ ≤ 1 ∧ ‖X i*F i - Y i‖ ≤ r ∧ ‖F i-1‖ ≤ t)
    (signal : r+t < evaluate u (fun i => score a (X i) (Y i))) : ¬ Matches V u v := by
  intro eq
  apply signal.not_ge
  rw [eq _ test,evaluation]
  calc
    _ ≤ ∑ i, v i * (r+t) := by
      apply sum_le_sum
      intro i _
      rcases (pos i).eq_or_lt with zero|hi
      · rw [← zero,zero_mul,zero_mul]
      obtain ⟨hx,he,hf⟩ := good i hi
      exact mul_le_mul_of_nonneg_left
        ((close_score _ _ _ _ _ ha hx he).trans (add_le_add_right hf _)) hi.le
    _ = _ := by rw [← sum_mul,hv,one_mul]

end Bridge251
#print axioms Bridge251.path_law
#print axioms Bridge251.score_obstruction
