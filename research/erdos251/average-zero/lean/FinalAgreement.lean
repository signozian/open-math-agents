import AimSpread
import SuffixBudget

/-!
If the number of omissions is at least the bit budget of the
denominators, the markers agree at the final input cut.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n i k : ℕ} {A E : Finset ℕ}

def reference (n : ℕ) := walk ∅ (refSum n) n

theorem node_error (n i : ℕ) (A : Finset ℕ) :
    |node n A i - walk A (truncated A (2*n)) i| =
      (2:ℝ)^(kept A i)*|truncated A (2*n)-aim n A| := by
  rw [node,expand_walk,expand_walk,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(kept A i)),abs_sub_comm]

theorem final_error (s : A ⊆ range n) (t : k ≤ A.card) :
    (2:ℝ)^k * first n A * |node n A n - reference n| ≤ 1/4 := by
  have a := size_eq A n
  rw [inter_eq_right.mpr s] at a
  rw [reference,← same_suffix s,node_error]
  have b := distance_to_aim n A
  have w := (radius_anti (show k+kept A n ≤ n by omega))
  have z := b.trans (div_le_div_of_nonneg_right w (by norm_num))
  rw [radius,div_right_comm,pow_add] at z
  have v := (le_div_iff₀ (by positivity)).mp z
  linarith only [v]

theorem final_quarter (s : A ⊆ range n) (t : k ≤ A.card)
    (b : first n E ≤ 2^k) :
    (first n A:ℝ)*first n E*|node n A n - reference n| ≤ 1/4 := by
  rw [mul_comm (first n A:ℝ)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast b : (first n E:ℝ) ≤ 2^k) (Nat.cast_nonneg _)) (abs_nonneg _)).trans
    (final_error s t)

theorem final_agree (s : A ⊆ range n) (u : E ⊆ range n)
    (t : k ≤ A.card) (v : k ≤ E.card)
    (a : first n A ≤ 2^k) (b : first n E ≤ 2^k) :
    node n A n = node n E n := by
  apply cleared_product (node_first _ _ _) (node_first _ _ _) (first_pos n A) (first_pos n E)
  have d := abs_sub_le (node n A n) (reference n) (node n E n)
  rw [abs_sub_comm (reference n)] at d
  have e := mul_le_mul_of_nonneg_left d
    (show (0:ℝ) ≤ (first n A:ℝ)*first n E by positivity)
  linarith only [e,final_quarter s t b,final_quarter u v a]

end Average251
#print axioms Average251.node_error
#print axioms Average251.final_error
#print axioms Average251.final_agree
