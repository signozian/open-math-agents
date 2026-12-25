import Grid
import LawExtension

/-!
Optimization over polynomials on a finite grid. Evaluation at any point
has a minimizer. This proof uses q+1 interpolation values as coordinates.
-/
noncomputable section
namespace Joint251
open Polynomial Finset
open scoped Polynomial

def withinGrid (q R : ℕ) (c : ℕ → ℝ) (P : ℝ[X]) :=
  P.natDegree ≤ q ∧ ∀ j ≤ R, P.eval (j:ℝ) ∈ Set.Icc 0 (c j)

theorem minimum (q R : ℕ) (hq : q ≤ R) (c : ℕ → ℝ) (hc : ∀ j ≤ R, 0 ≤ c j)
    (x : ℝ) : ∃ P : ℝ[X], withinGrid q R c P ∧
      ∀ Q, withinGrid q R c Q → P.eval x ≤ Q.eval x := by
  let v (i : Fin (q+1)) := (i.val:ℝ)
  have inj : Set.InjOn v (univ : Finset (Fin (q+1))) := by
    intro i _ j _ he
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = j.val from he)
  let B := Lagrange.interpolate univ v
  have cont (y : ℝ) : Continuous (fun z => (B z).eval y) := by
    let e : (Fin (q+1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => (B z).eval y
        map_add' := by intro a b; simp
        map_smul' := by intro a b; simp [eval_smul] }
    exact e.continuous_of_finiteDimensional
  let box := Set.Icc (0 : Fin (q+1) → ℝ) (fun i => c i)
  let E := {z : Fin (q+1) → ℝ | ∀ j ≤ R, (B z).eval (j:ℝ) ∈ Set.Icc 0 (c j)}
  have compact : IsCompact (box ∩ E) := by
    apply isCompact_Icc.inter_right
    unfold E
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_Icc.preimage (cont j)
  have ne : (box ∩ E).Nonempty := by
    refine ⟨0,⟨le_rfl,fun i => hc i (by omega)⟩,fun j hj => ?_⟩
    simp [hc j hj]
  obtain ⟨z,⟨_,hz⟩,best⟩ := compact.exists_isMinOn ne (cont x).continuousOn
  refine ⟨B z,⟨?_,hz⟩,?_⟩
  · by_cases zero : B z = 0
    · simp [zero]
    have lt : (B z).degree < ↑(q+1:ℕ) := by
      simpa [B] using Lagrange.degree_interpolate_lt z inj
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt zero).mpr lt)
  · intro Q hQ
    let w := fun i => Q.eval (v i)
    have eq : Q = B w := by
      apply Lagrange.eq_interpolate inj
      rw [card_univ,Fintype.card_fin]
      exact (natDegree_le_iff_degree_le.mp hQ.1).trans_lt (by exact_mod_cast Nat.lt_succ_self q)
    have he : w ∈ box ∩ E := by
      refine ⟨⟨fun i => (hQ.2 i (by omega)).1,fun i => (hQ.2 i (by omega)).2⟩,?_⟩
      intro j hj
      rw [← eq]
      exact hQ.2 j hj
    rw [eq]
    exact best he

theorem direction (q R : ℕ) (c : ℕ → ℝ) (P Q : ℝ[X])
    (hp : withinGrid q R c P) (hq : withinGrid q R c Q)
    (x : ℝ) (best : ∀ U, withinGrid q R c U → P.eval x ≤ U.eval x)
    (H : ℝ[X]) (dH : H.natDegree ≤ q)
    (good : ∀ j ≤ R, ∃ a : ℝ, 0 ≤ a ∧ H.eval (j:ℝ) = a * (Q-P).eval (j:ℝ)) :
    0 ≤ H.eval x := by
  choose! a ha ea using good
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i : Fin (R+1) => a i)).bddAbove
  let L := max M 1
  have lp : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  let U := P + C (1/L)*H
  have inside : withinGrid q R c U := by
    refine ⟨(natDegree_add_le _ _).trans (max_le hp.1 ((natDegree_C_mul_le _ _).trans dH)),?_⟩
    intro j hj
    have top : a j ≤ L := le_trans (hM (Set.mem_range_self (⟨j,by omega⟩ : Fin (R+1))))
      (le_max_left _ _)
    have bottom := div_nonneg (ha j hj) lp.le
    have small := sub_nonneg.mpr ((div_le_one lp).mpr top)
    have id : U.eval (j:ℝ) =
        (1-a j/L)*P.eval (j:ℝ) + (a j/L)*Q.eval (j:ℝ) := by
      unfold U
      rw [eval_add,eval_mul,eval_C,ea j hj,eval_sub]
      ring
    rw [id]
    exact ⟨add_nonneg (mul_nonneg small (hp.2 j hj).1) (mul_nonneg bottom (hq.2 j hj).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hp.2 j hj).2 small)
        (mul_le_mul_of_nonneg_left (hq.2 j hj).2 bottom)).trans_eq (by ring)⟩
  have up := best U inside
  simp only [U,eval_add,eval_mul,eval_C,le_add_iff_nonneg_right] at up
  exact nonneg_of_mul_nonneg_right up (by positivity)

end Joint251
#print axioms Joint251.minimum
#print axioms Joint251.direction
