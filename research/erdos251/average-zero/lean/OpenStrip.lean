import FinalAgreement
import CoveringStrips

/-!
An unaltered block places the rational marker in a short interval.
The forward height control is independent of how far the input extends.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def fresh (A : Finset ℕ) (i m : ℕ) : Prop := ∀ u, i ≤ u → u < i+m → u ∉ A

def nearBlock (n : ℕ) (A : Finset ℕ) (i m : ℕ) : Prop :=
  |(2:ℝ)^m * node n A i - originalBlock i m| ≤ 2^75

variable {n i j m k : ℕ} {A E : Finset ℕ}

theorem horizon_cap (h : i ≤ 2^32) : horizon i ≤ (2:ℝ)^74 := by
  have l : (i:ℝ) ≤ 2^32 := by exact_mod_cast h
  unfold horizon
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (add_le_add_left l 1048576) 2) (by norm_num : (0:ℝ) ≤ 1000))
  norm_num

theorem track_bound (l : j ≤ n) (A : Finset ℕ) :
    |node n A j - walk A (truncated A (2*n)) j| ≤ 1 := by
  rw [node_error,mul_comm,← le_div_iff₀ (by positivity : (0:ℝ) < 2^kept A j)]
  have z := radius_anti ((kept_small A j).trans l)
  have v := close_aim n A
  change _ ≤ radius (kept A j)
  linarith only [v,z,radius_pos n]

theorem near_fresh (hn : 2^32 ≤ n) (l : i+m ≤ 2^32)
    (c : (paid n A).card ≤ 172032) (ok : fresh A i m) :
    nearBlock n A i m := by
  have h : 32 ≤ n := by omega
  have v := suffix_bound h c (l.trans hn)
  have u := (cut_bounds (A:=A) (show i+m ≤ 2*n by omega)).1
  obtain ⟨a,b⟩ := abs_le.mp (track_bound (l.trans hn) A)
  unfold nearBlock node
  rw [← block_walk _ _ _ ok,abs_le]
  unfold node at a b
  constructor <;> linarith only [a,b,u,v,horizon_cap l]

theorem two_fresh (a : nearBlock n A i m) (b : nearBlock n E i m) :
    (2:ℝ)^m * |node n A i-node n E i| ≤ 2^76 := by
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^m),← abs_mul,mul_sub,abs_le]
  obtain ⟨x,y⟩ := abs_le.mp a
  obtain ⟨z,w⟩ := abs_le.mp b
  constructor <;> linarith only [x,y,z,w]

theorem strip_small (a : nearBlock n A i m) (b : nearBlock n E i m) (l : k+77 ≤ m) :
    (2:ℝ)^k * |node n A i-node n E i| < 1 := by
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l) (abs_nonneg (node n A i-node n E i))
  rw [pow_add] at u
  linarith only [u,two_fresh a b]

theorem strip_agree (s : nearBlock n A i m) (u : nearBlock n E i m)
    (l : 2*k+77 ≤ m) (a : first n A ≤ 2^k) (b : first n E ≤ 2^k) :
    node n A i = node n E i := by
  apply cleared_product (node_first _ _ _) (node_first _ _ _) (first_pos n A) (first_pos n E)
  have v : (first n A:ℝ)*first n E ≤ 2^(2*k) := by
    rw [two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul a b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right v (abs_nonneg _)) (strip_small s u l)

end Average251
#print axioms Average251.horizon_cap
#print axioms Average251.near_fresh
#print axioms Average251.two_fresh
#print axioms Average251.strip_agree
