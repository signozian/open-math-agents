import PoissonBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
Scalar positivity for a truncated Poisson moment problem. All polynomials
are real. A polynomial nonnegative on a finite grid is evaluated against
the full Poisson law, with an explicit sufficient endpoint.
-/
noncomputable section
namespace MarkedSieve
open Finset Polynomial
open scoped Polynomial

theorem falling_basis (r : ℕ) (P : ℝ[X]) (h : P.natDegree ≤ r) :
    ∃ c : ℕ → ℝ, ∀ n : ℕ, P.eval (n:ℝ) = poly r c n := by
  induction r generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0,?_⟩
    intro n
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    conv_lhs => rw [eq]
    simp [poly]
  | succ r ih =>
    let k := r+1
    let a := P.coeff k
    let Q := descPochhammer ℝ k
    have top : Q.coeff k = 1 := by
      have m := monic_descPochhammer ℝ k
      rw [Monic,leadingCoeff,descPochhammer_natDegree] at m
      exact m
    have deg : (P-C a * Q).natDegree ≤ r := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff_sub,coeff_C_mul]
      by_cases e : i = k
      · rw [e,top,mul_one]; exact sub_self _
      have hp := coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < i by unfold k at e; omega)
      have hq : Q.natDegree < i := by
        rw [show Q = descPochhammer ℝ k from rfl,descPochhammer_natDegree]
        unfold k at *
        omega
      rw [hp,coeff_eq_zero_of_natDegree_lt hq,mul_zero,sub_zero]
    obtain ⟨c,hc⟩ := ih _ deg
    refine ⟨fun i => if i = k then a else c i,?_⟩
    intro n
    have prev := hc n
    rw [eval_sub,eval_mul,eval_C,show Q = descPochhammer ℝ k from rfl,
      descPochhammer_eval_eq_descFactorial] at prev
    change P.eval (n:ℝ) = ∑ i ∈ range (k+1), (if i=k then a else c i)*(n.descFactorial i:ℝ)
    rw [sum_range_succ,if_pos rfl]
    have same : (∑ i ∈ range k, (if i=k then a else c i)*(n.descFactorial i:ℝ)) =
        poly r c n := by
      refine sum_congr rfl ?_
      intro i hi
      rw [if_neg (ne_of_lt (mem_range.mp hi))]
    rw [same]
    linarith

def functional (l : ℝ) (P : ℝ[X]) := ∑' n : ℕ, P.eval (n:ℝ) * wt l n

theorem polynomial_summable (l : ℝ) (P : ℝ[X]) :
    Summable (fun n : ℕ => P.eval (n:ℝ) * wt l n) := by
  obtain ⟨c,h⟩ := falling_basis P.natDegree P le_rfl
  simp_rw [h]
  exact (mass_sum l _ _).summable

theorem functional_sub (l t : ℝ) (P Q : ℝ[X]) :
    functional l (P-C t*Q) = functional l P-t*functional l Q := by
  unfold functional
  simp only [eval_sub,eval_mul,eval_C,sub_mul,mul_assoc]
  rw [Summable.tsum_sub (polynomial_summable l P) ((polynomial_summable l Q).mul_left t),
    tsum_mul_left]

theorem endpoint_positive (l t : ℝ) (r R : ℕ) (hl : 0 ≤ l)
    (ht : 0 < t) (ht1 : t ≤ 1) (gate : (1+t)*(r+2*l*t) ≤ 2*t*R)
    (Q : ℝ[X]) (deg : Q.natDegree ≤ r) (pos : ∀ n : ℕ, 0 ≤ Q.eval (n:ℝ)) :
    0 ≤ functional l ((C (R:ℝ) - X)*Q) := by
  obtain ⟨c,h⟩ := falling_basis r Q deg
  have hp (n : ℕ) : 0 ≤ poly r c n := (h n).symm ▸ pos n
  let g (n : ℕ) := poly r c n*wt l n
  have h0 : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg fun n =>
    mul_nonneg (hp n) (show 0 ≤ wt l n by unfold wt; positivity)
  have cut : (∑' n : ℕ, (n:ℝ)*g n) ≤ R * (∑' n : ℕ, g n) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t by positivity)
    rw [← mul_assoc]
    exact (poisson_bound l t r c hl ht ht1 hp).trans
      (mul_le_mul_of_nonneg_right gate h0)
  have id (n : ℕ) : ((C (R:ℝ)-X)*Q).eval (n:ℝ)*wt l n =
      (R:ℝ)*g n-(n:ℝ)*g n := by
    rw [eval_mul,eval_sub,eval_C,eval_X,h]
    unfold g
    ring
  unfold functional
  simp_rw [id]
  rw [Summable.tsum_sub ((mass_sum l r c).summable.mul_left (R:ℝ))
    (moment_sum l r c).summable,tsum_mul_left]
  exact sub_nonneg.mpr cut

#print axioms MarkedSieve.falling_basis
#print axioms MarkedSieve.endpoint_positive
end MarkedSieve
