import Mathlib.Tactic

/-!
Turn a shortage of resonances for each pair of alternative omissions
into a uniform average bound across a stretch of observation times.
-/
noncomputable section
namespace Thin251
open Finset
variable {ι κ : Type*}

theorem bad_times (T : Finset ι) (J : Finset κ) (pos : 0 < J.card)
    (bad : ι → κ → Prop) [∀ i j, Decidable (bad i j)] (δ : ℝ)
    (rare : ∀ j ∈ J, ((T.filter (fun i => bad i j)).card:ℝ) ≤ δ*T.card) :
    ((T.filter (fun i => J.card ≤ 2*(J.filter (bad i)).card)).card:ℝ) ≤
       2*δ*T.card := by
  let E := T.filter (fun i => J.card ≤ 2*(J.filter (bad i)).card)
  have swap : (∑ i ∈ T, ((J.filter (bad i)).card:ℝ)) =
      ∑ j ∈ J, ((T.filter (fun i => bad i j)).card:ℝ) := by
    have mA (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
        ((S.filter p).card:ℝ) = ∑ i ∈ S, if p i then 1 else 0 := by
      rw [← sum_filter]
      simp
    have mB (S : Finset κ) (p : κ → Prop) [DecidablePred p] :
        ((S.filter p).card:ℝ) = ∑ i ∈ S, if p i then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [mA,mB]
    exact sum_comm
  have low (i : ι) (hi : i ∈ E) : (J.card:ℝ) ≤ 2*((J.filter (bad i)).card:ℝ) := by
    exact_mod_cast (mem_filter.mp hi).2
  have a := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,← mul_sum] at a
  have b : (∑ i ∈ E, ((J.filter (bad i)).card:ℝ)) ≤
      (∑ i ∈ T, ((J.filter (bad i)).card:ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have c := sum_le_sum rare
  rw [sum_const,nsmul_eq_mul,← swap] at c
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : (0:ℝ)<J.card)
  change E.card * (J.card:ℝ) ≤ _
  linarith only [a,b,c]

theorem exceptional_sum (T E : Finset ι) (sub : E ⊆ T) (f : ι → ℂ) (ε : ℝ)
    (he : 0 ≤ ε) (norm : ∀ i ∈ T, ‖f i‖ ≤ 1)
    (good : ∀ i ∈ T, i ∉ E → ‖f i‖ ≤ ε) :
    (∑ i ∈ T, ‖f i‖) ≤ E.card + T.card * ε := by
  classical
  have h (i : ι) (hi : i ∈ T) :
      ‖f i‖ ≤ (if i ∈ E then (1:ℝ) else 0) + ε := by
    split
    · exact (norm i hi).trans (le_add_of_nonneg_right he)
    · simpa using good i hi (by assumption)
  have r := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,show T.filter (fun i => i ∈ E) = E by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)] at r
  simpa using r

end Thin251
#print axioms Thin251.bad_times
#print axioms Thin251.exceptional_sum
