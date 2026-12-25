import Reprice

/-!
Pass from the scalar redistribution to an actual law on rows and marked
sets. Positivity only on rows compatible with the tested set suffices.
-/
noncomputable section
namespace Joint251
open Finset
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
variable {R q : ℕ} {l : ℝ}

theorem move_mass (P : Table (Fintype.card ι) R q l) (D : Finset ι → Ω → ℝ)
    (f : Ω → ℝ) (S : Finset ι) :
    mass (fun x => adjust P (fun T => D T x) S) f = adjust P (fun T => mass (D T) f) S := by
  by_cases h : S.card ≤ R
  · simp only [mass,adjust,if_pos h,add_mul,sum_add_distrib]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    simp_rw [mul_assoc, sum_mul]
    rw [← mul_sum,sum_comm]
  · simp [mass,adjust,h]

theorem cap_law (P : Table (Fintype.card ι) R q l) (hl : 0 ≤ l)
    (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Finset ι → Ω → Prop) (nested : ∀ S U, S ⊆ U → ∀ x, C U x → C S x)
    (D : Finset ι → Ω → ℝ) (pos : ∀ T x, 0 ≤ D T x)
    (support : ∀ T x, ¬ C T x → D T x = 0)
    (insert_bound : ∀ U, ∀ f ∈ V, (∀ x, C U x → 0 ≤ f x) →
       (∑ T ∈ above U (U.card+1), mass (D T) f) ≤ l * mass (D U) f) :
    ∃ b : Finset ι → Ω → ℝ, (∀ T x, 0 ≤ b T x) ∧
      (∀ T x, b T x ≠ 0 → T.card ≤ R ∧ C T x) ∧
      ∀ f ∈ V, ∀ J : Finset ι, J.card ≤ q →
        joint J (fun T => mass (b T) f) = joint J (fun T => mass (D T) f) := by
  let A (S : Finset ι) (x : Ω) := adjust P (fun T => D T x) S
  have local_pos (S : Finset ι) (f : Ω → ℝ) (hf : f ∈ V)
      (ok : ∀ x, S.card ≤ R ∧ C S x → 0 ≤ f x) : 0 ≤ mass (A S) f := by
    unfold A
    rw [move_mass]
    by_cases hs : S.card ≤ R
    · have up (U : Finset ι) (su : S ⊆ U) (x : Ω) (hx : C U x) :
          0 ≤ f x := ok x ⟨hs,nested S U su x hx⟩
      apply adjust_pos P hl
      · intro U su
        apply sum_nonneg
        intro x _
        by_cases hu : C U x
        · exact mul_nonneg (pos U x) (up U su x hu)
        · simp [support U x hu]
      · exact fun U su => insert_bound U f hf (up U su)
    · simp [adjust,hs]
  choose b pb sb eb using fun S =>
    extend V one (fun x => S.card ≤ R ∧ C S x) (A S) (local_pos S)
  refine ⟨b,pb,fun T x hx => by_contra (fun h => hx (sb T x h)),?_⟩
  intro f hf J hj
  have id (T : Finset ι) : mass (b T) f = adjust P (fun U => mass (D U) f) T :=
    (eb T f hf).trans (move_mass P D f T)
  simp_rw [id]
  exact preserve P _ J hj

theorem total (D : Finset ι → Ω → ℝ) :
    joint ∅ (fun T => mass (D T) (fun _ => 1)) = ∑ T, ∑ x, D T x := by
  simp [joint, mass]

end Joint251
#print axioms Joint251.cap_law
#print axioms Joint251.total
