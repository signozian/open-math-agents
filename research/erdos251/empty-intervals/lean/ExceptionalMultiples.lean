import PrimeRatio

/-!
A single divisibility progression contains all the remaining hits.
No assumption on irrationality appears in this decomposition.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def shortMask (n L U j : ℕ) (A : Finset ℕ) : Prop :=
  first n A ≤ 2^j ∧ active n L U A

def shortList (n L U j : ℕ) :=
  (range n).powerset.filter (shortMask n L U j)

variable {n L U j : ℕ} {A E : Finset ℕ}

theorem short_error (l : 0 < L) (u : U ≤ 2^n) (v : 2^(2*j) ≤ L)
    (s : A ∈ shortList n L U j) :
    (2:ℝ)^(2*j)*|node n A n-reference n| ≤ 1/8 := by
  obtain ⟨a,_,b⟩ := mem_filter.mp s
  have x : (2:ℝ)^(2*j) ≤ (L:ℝ) := by exact_mod_cast v
  have z := x.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=A.card)))
  exact (mul_le_mul_of_nonneg_right z (abs_nonneg _)).trans
    (marker_radius l u (mem_powerset.mp a) b)

theorem common_marker (l : 0 < L) (u : U ≤ 2^n) (v : 2^(2*j) ≤ L)
    (s : A ∈ shortList n L U j) (t : E ∈ shortList n L U j) :
    node n A n = node n E n := by
  have a := short_error l u v s
  have b := short_error l u v t
  have z := abs_sub_le (node n A n) (reference n) (node n E n)
  rw [abs_sub_comm (reference n)] at z
  have q := mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2^(2*j))
  have e : (2:ℝ)^(2*j)*|node n A n-node n E n| < 1 := by linarith only [a,b,q]
  have w : (first n A:ℝ)*first n E ≤ 2^(2*j) := by
    rw [two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul (mem_filter.mp s).2.1 (mem_filter.mp t).2.1
  apply cleared_product (node_first _ _ _) (node_first _ _ _) (first_pos n A) (first_pos n E)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w (abs_nonneg _)) e

theorem under_same_odd (h : core n A = core n E) (s : first n A ≤ first n E) :
    first n A ∣ first n E := by
  rw [(core_spec n A).2,(core_spec n E).2,h] at s ⊢
  have a := Nat.le_of_mul_le_mul_right s (core_pos _ _)
  have b : twos n A ≤ twos n E := by
    by_contra! e
    exact a.not_gt (Nat.pow_lt_pow_right (by decide) e)
  exact mul_dvd_mul_right (pow_dvd_pow 2 b) _

theorem one_progression (l : 0 < L) (u : U ≤ 2^n) (v : 2^(2*j) ≤ L)
    (z : (shortList n L U j).Nonempty) :
    ∃ A ∈ shortList n L U j, ∀ E ∈ shortList n L U j, first n A ∣ first n E := by
  obtain ⟨A,s,b⟩ := exists_min_image (shortList n L U j) (first n) z
  exact ⟨A,s,fun E t => under_same_odd (same_core (common_marker l u v s t)) (b E t)⟩

end Interval251
#print axioms Interval251.short_error
#print axioms Interval251.common_marker
#print axioms Interval251.under_same_odd
#print axioms Interval251.one_progression
