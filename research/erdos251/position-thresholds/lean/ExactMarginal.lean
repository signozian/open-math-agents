import WeightedExtension

/-!
Recover a positive law on the prescribed bucket, exactly matching
every test in V, from a mixing bound and a reverse L1 inequality.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι : Type*} [Fintype ι]

def Matches (V : Submodule ℝ (ι → ℝ)) (u v : ι → ℝ) :=
  ∀ f ∈ V, evaluate u f = evaluate v f

theorem exact_marginal (V : Submodule ℝ (ι → ℝ)) (u w : ι → ℝ)
    (hu : ∑ i, u i = 1) (hw : ∀ i, 0 ≤ w i)
    (base : (fun _ => (1:ℝ)) ∈ V)
    (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 ≤ δ) (small : δ * C < 1)
    (mix : ∀ f ∈ V, |evaluate u f - evaluate w f| ≤ δ * cost u f)
    (rev : ∀ f ∈ V, cost u f ≤ C * cost w f) :
    ∃ v : ι → ℝ, (∑ i, v i) = 1 ∧ Matches V u v ∧
      ∀ i, 0 ≤ v i ∧ (0 < v i ↔ 0 < w i) ∧ |v i - w i| ≤ δ * C * w i := by
  let a (i : ι) := δ * C * w i
  have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg (mul_nonneg hd hc) (hw i)
  have b (f : ι → ℝ) (hf : f ∈ V) :
      |(evaluate u - evaluate w) f| ≤ cost a f := by
    refine (mix f hf).trans ((mul_le_mul_of_nonneg_left (rev f hf) hd).trans_eq ?_)
    simp only [cost,a,mul_sum,mul_assoc]
  obtain ⟨z,hz,ok⟩ := weighted_extension V _ a ha b
  let v (i : ι) := w i + z i
  have h (f : ι → ℝ) (hf : f ∈ V) : evaluate u f = evaluate v f := by
    have t : evaluate u f - evaluate w f = evaluate z f := ok f hf
    rw [sub_eq_iff_eq_add.mp t]
    simp only [evaluation,v,add_mul,sum_add_distrib,add_comm]
  refine ⟨v,?_,h,?_⟩
  · simpa [evaluation,hu] using (h _ base).symm
  · intro i
    have t := abs_le.mp (hz i)
    unfold a at t
    have upper := mul_le_mul_of_nonneg_right small.le (hw i)
    refine ⟨by unfold v; linarith,?_,?_⟩
    · constructor
      · intro hpos
        by_contra! hzero
        have e := le_antisymm hzero (hw i)
        unfold v at hpos
        rw [e] at t hpos
        linarith
      · intro hpos
        unfold v
        linarith only [t.1,mul_lt_mul_of_pos_right small hpos]
    · change |w i + z i - w i| ≤ a i
      rw [add_sub_cancel_left]
      exact hz i

end Bridge251
#print axioms Bridge251.exact_marginal
