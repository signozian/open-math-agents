import CubeVolume

/-!
A shifted system of linear inequalities on integer pivots. Its width
after thickening increases by at most the sum of absolute values on
a row. No rationality of the coefficients is required.
-/
noncomputable section
namespace Erase251
open MeasureTheory Set Finset

variable {n : ℕ}

theorem box_variation (M : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℤ} {t : Fin n → ℝ}
    (ct : t ∈ cube x) (i : Fin n) :
    |M.mulVec t i - M.mulVec (fun j => (x j:ℝ)) i| ≤ ∑ j, |M i j| := by
  have loc (j : Fin n) : |t j - (x j:ℝ)| ≤ 1 := by
    obtain ⟨a,b⟩ := ct j (Set.mem_univ j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← Pi.sub_apply,← Matrix.mulVec_sub]
  simp only [Matrix.mulVec,dotProduct,Pi.sub_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (loc j)

theorem boxes (F : Finset (Fin n → ℤ)) (M : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (w R : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ R)
    (rows : ∀ i, ∑ j, |M i j| ≤ R)
    (hit : ∀ x ∈ F, ∀ i, |M.mulVec (fun j => (x j:ℝ)) i - a i| ≤ w) :
    |M.det| * F.card ≤ (2*(w+R))^n := by
  let l (i : Fin n) := a i - (w+R)
  let u (i : Fin n) := a i + (w+R)
  have le : l ≤ u := fun i => by unfold l u; linarith
  have sub : M.toLin' '' thick F ⊆ Set.Icc l u := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨x,hx,ct⟩ := Set.mem_iUnion₂.mp ht
    have sz (i : Fin n) : |M.mulVec t i - a i| ≤ w+R := by
      have b := abs_sub_le (M.mulVec t i) (M.mulVec (fun j => (x j:ℝ)) i) (a i)
      exact b.trans ((add_le_add ((box_variation M ct i).trans (rows i)) (hit x hx i)).trans_eq
        (add_comm _ _))
    rw [Matrix.toLin'_apply]
    exact ⟨fun i => by unfold l; linarith [(abs_le.mp (sz i)).1],
      fun i => by unfold u; linarith [(abs_le.mp (sz i)).2]⟩
  have ne : volume (Set.Icc l u) ≠ ⊤ := measure_Icc_lt_top.ne
  have c := ENNReal.toReal_mono ne (measure_mono sub)
  rw [image_vol,Real.volume_Icc_pi_toReal le] at c
  have e (i : Fin n) : u i-l i = 2*(w+R) := by unfold u l; ring
  simpa only [e,prod_const,card_univ,Fintype.card_fin] using c

end Erase251
#print axioms Erase251.box_variation
#print axioms Erase251.boxes
