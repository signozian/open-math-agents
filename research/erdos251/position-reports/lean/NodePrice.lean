import CosineNodes

/-!
The exact absolute coefficient sum is the Chebyshev value at three.
The simple bound by the sixth power per inspected letter suffices.
-/
noncomputable section
namespace Report251
open Finset Polynomial

def chebValue (q : ℕ) := eval (3:ℝ) (Chebyshev.T ℝ q)

theorem cheb_next (q : ℕ) : chebValue (q+2) = 6*chebValue (q+1)-chebValue q := by
  simp only [chebValue,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Chebyshev.T_add_two,
    eval_sub,eval_mul,eval_ofNat,eval_X]
  ring

theorem at_three (q : ℕ) : chebValue q ≤ 6^q := by
  have h (n : ℕ) : 0 ≤ chebValue n ∧ chebValue n ≤ chebValue (n+1) ∧
      chebValue n ≤ 6^n ∧ chebValue (n+1) ≤ 6^(n+1) := by
    induction n with
    | zero => norm_num [chebValue]
    | succ n ih =>
      obtain ⟨a,b,_,e⟩ := ih
      rw [cheb_next]
      exact ⟨a.trans b,by linarith,e,by rw [pow_succ' 6 (n+1)]; linarith⟩
  exact (h q).2.2.1

theorem price_exact {q : ℕ} (hq : 0 < q) : price (nodes q) = chebValue q := by
  let Q : ℝ[X] := (Chebyshev.T ℝ q).comp (4*X-1)
  have deg : Q.degree < (univ : Finset (Fin (q+1))).card := by
    have l : (4*X-1 : ℝ[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
    have e : Q.natDegree ≤ q := by
      unfold Q
      rw [natDegree_comp,Chebyshev.natDegree_T]
      simpa using Nat.mul_le_mul_left q l
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le e
  have vals (i : Fin (q+1)) : eval (nodes q i) Q = (-1:ℝ)^i.val := by
    unfold Q
    rw [eval_comp]
    have t : eval (nodes q i) (4*X-1) = Real.cos ((i.val:ℝ)*Real.pi/q) := by
      simp only [eval_sub,eval_mul,eval_ofNat,eval_X,eval_one,nodes]
      ring
    rw [t,Chebyshev.T_real_cos]
    push_cast
    rw [show (q:ℝ) * (i.val*Real.pi/q) = i.val*Real.pi by
      field_simp [show (q:ℝ) ≠ 0 by positivity],Real.cos_nat_mul_pi]
  have endval : eval 1 Q = chebValue q := by
    unfold Q chebValue
    rw [eval_comp]
    norm_num
  have h := congrArg (eval (1:ℝ)) (Lagrange.eq_interpolate (v := nodes q)
    ((nodes_anti hq).injective.injOn (s := ↑(univ : Finset (Fin (q+1))))) deg)
  rw [endval,Lagrange.interpolate_apply,eval_finsetSum] at h
  rw [price,h]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,vals,alternating _ (nodes_anti hq) (nodes_half q)]
  rfl

theorem price_bound {q : ℕ} (hq : 0 < q) : price (nodes q) ≤ 6^q :=
  (price_exact hq).trans_le (at_three _)

end Report251
#print axioms Report251.at_three
#print axioms Report251.price_exact
#print axioms Report251.price_bound
