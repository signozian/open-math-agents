import GridMinimum

/-!
One optimizer works for every point to the right of the grid.
Dividing out a right-hand zero preserves signs on the grid and frees
one degree. Multiplication by R-X can then reverse the test at R+1.
-/
noncomputable section
namespace Joint251
open Polynomial
open scoped Polynomial

def aligned (R : ℕ) (D H : ℝ[X]) :=
  ∀ j ≤ R, ∃ a : ℝ, 0 ≤ a ∧ H.eval (j:ℝ) = a * D.eval (j:ℝ)

theorem remove_root (R : ℕ) (D H : ℝ[X]) (ok : aligned R D H) (ne : H ≠ 0)
    (u : ℝ) (hu : R < u) (zero : H.eval u = 0) :
    ∃ G : ℝ[X], G ≠ 0 ∧ G.natDegree < H.natDegree ∧ aligned R D G := by
  obtain ⟨Q,eq⟩ := dvd_iff_isRoot.mpr (show H.IsRoot u from zero)
  have nq : Q ≠ 0 := by
    intro e
    rw [e,mul_zero] at eq
    exact ne eq
  refine ⟨-Q,neg_ne_zero.mpr nq,?_,?_⟩
  · rw [natDegree_neg,eq,natDegree_mul (X_sub_C_ne_zero _) nq,natDegree_X_sub_C]
    omega
  · intro j hj
    obtain ⟨a,ha,ea⟩ := ok j hj
    have jp : 0 < u-j := sub_pos.mpr (lt_of_le_of_lt (by exact_mod_cast hj) hu)
    refine ⟨a/(u-j),div_nonneg ha jp.le,?_⟩
    rw [eval_neg,div_mul_eq_mul_div,eq_div_iff jp.ne']
    rw [eq,eval_mul,eval_sub,eval_X,eval_C] at ea
    rw [← ea]
    ring

theorem no_direction (q R : ℕ) (D : ℝ[X])
    (minimize : ∀ H : ℝ[X], H.natDegree ≤ q → aligned R D H → 0 ≤ H.eval (R+1:ℝ))
    (m : ℕ) (H : ℝ[X]) (ne : H ≠ 0) (d : H.natDegree ≤ m)
    (small : m < q) (ok : aligned R D H) : False := by
  induction m using Nat.strong_induction_on generalizing H with
  | h m ih =>
    have pos := minimize H (by omega) ok
    have cancel : H.eval (R+1:ℝ) = 0 := by
      have plus := minimize (-((X-C (R:ℝ))*H)) (by
        rw [natDegree_neg]
        exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)) (by
          intro j hj
          obtain ⟨a,ha,ea⟩ := ok j hj
          refine ⟨((R:ℝ)-j)*a,mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) ha,?_⟩
          rw [eval_neg,eval_mul,eval_sub,eval_X,eval_C,ea]
          ring)
      rw [eval_neg,eval_mul,eval_sub,eval_X,eval_C] at plus
      linarith
    obtain ⟨G,ng,deg,g⟩ := remove_root R D H ok ne _ (by linarith) cancel
    exact ih G.natDegree (by omega) G ng le_rfl (by omega) g

theorem common (q R : ℕ) (hq : q ≤ R) (c : ℕ → ℝ) (hc : ∀ j ≤ R, 0 ≤ c j) :
    ∃ P : ℝ[X], withinGrid q R c P ∧
      ∀ Q, withinGrid q R c Q → ∀ t : ℕ, R < t → P.eval (t:ℝ) ≤ Q.eval (t:ℝ) := by
  obtain ⟨P,hp,best⟩ := minimum q R hq c hc (R+1:ℝ)
  refine ⟨P,hp,?_⟩
  intro Q hQ t ht
  let D := Q-P
  have deg : D.natDegree ≤ q := (natDegree_sub_le _ _).trans (max_le hQ.1 hp.1)
  have ok : aligned R D D := fun j _ => ⟨1,one_pos.le,(one_mul _).symm⟩
  have pos := direction q R c P Q hp hQ _ best D deg ok
  by_contra! fail
  have neg : D.eval (t:ℝ) < 0 := by rw [show D = Q-P from rfl,eval_sub]; linarith
  have ne : D ≠ 0 := by intro h; simp [h] at neg
  have rt : (R+1:ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u,bounds,root⟩ := intermediate_value_Icc' rt D.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (D.eval (t:ℝ)) (D.eval (R+1:ℝ)) from ⟨neg.le,pos⟩)
  obtain ⟨H,nh,d,h⟩ := remove_root R D D ok ne u (by linarith [bounds.1]) root
  exact no_direction q R D (direction q R c P Q hp hQ _ best)
    H.natDegree H nh le_rfl (d.trans_le deg) h

end Joint251
#print axioms Joint251.common
