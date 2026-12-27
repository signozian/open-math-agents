import MeanZeroCriterion
import RemoteVisits

/-!
A completely checked version reserves a single contiguous run
for which the preceding study already certified the arithmetic.
No value from the large external survey is used here.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Collision251

def Anchor (i : ℕ) :=
  InBand i ∧ ∀ q : ℕ, 0 < q → q ≤ 2^1120 →
    ∀ z : ℤ, 1 ≤ (2:ℝ)^4096*|(q:ℝ)*T i-z|

set_option exponentiation.threshold 8192 in
theorem anchor_exists : ∃ i, Anchor i := by
  obtain ⟨i,s,h⟩ := Carry251.protected_word
  have a : (2:ℝ)^2304 * multiplier ≤ 2^4096 := by
    exact_mod_cast (show (2:ℕ)^2304 * multiplier ≤ 2^4096 by decide)
  exact ⟨i,s,fun q p l z => (h.separation p l z).trans
    (mul_le_mul_of_nonneg_right a (abs_nonneg _))⟩

variable {i n m : ℕ} {A : Finset ℕ}

theorem block_tail (i m : ℕ) :
    T (i+m) = (2:ℝ)^m*T i - originalBlock i m := by
  have w (u : ℕ) : walk ∅ classicalTotal u = T u := by
    rw [← bare_value u]
    exact terminal ∅ u
  have t := block_walk (A:=∅) classicalTotal i m (fun _ _ _ => notMem_empty _)
  rwa [w,w] at t

set_option exponentiation.threshold 8192 in
theorem near_anchor (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (h : fresh A i 8192) (b : (paid n A).card ≤ 172032) :
    (2:ℝ)^8192*|node n A i-T i| ≤ 2^130 := by
  have w := s.1.rank.2
  have l : i+8192 ≤ n := by omega
  have g := suffix_bound (by omega : 32 ≤ n) b l
  have bound : (↑(i+8192:ℕ):ℝ) ≤ 42000000000000000 := by
    exact_mod_cast (show i+8192 ≤ 42000000000000000 by omega)
  have u := (cut_bounds (A:=A) (show i+8192 ≤ 2*n by omega)).1
  have v := (tail_height (i+8192)).2
  have a : horizon (i+8192) ≤ 2^129 := by
    unfold horizon
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (add_le_add_left bound 1048576) 2) (by norm_num : (0:ℝ) ≤ 1000))
    norm_num
  have e : T (i+8192) ≤ 2^129 := by
    apply v.trans
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (add_le_add_left bound 2) 2) (by norm_num : (0:ℝ) ≤ 100))
    norm_num
  obtain ⟨r,t⟩ := abs_le.mp (track_bound l A)
  have z : (2:ℝ)^8192*(node n A i-T i) = node n A (i+8192)-T (i+8192) := by
    rw [node,node,block_walk _ _ _ h,block_tail]
    ring
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^8192),← abs_mul,z,abs_le]
  constructor <;> linarith only [r,t,u,g,a,e,(tail_height (i+8192)).1]

end Average251
#print axioms Average251.anchor_exists
#print axioms Average251.block_tail
#print axioms Average251.near_anchor
