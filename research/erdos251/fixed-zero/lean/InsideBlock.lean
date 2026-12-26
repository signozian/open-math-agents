import NaturalCount

/-!
For a mask that hits the grid, an intact block in the first half
forces one rational point into an explicit interval. This only needs
the largest input prime, even when every later position is adversarial.
-/
noncomputable section
namespace Zero251
open Finset Erase251 Remote251

theorem at_end (A : Finset ℕ) (m : ℕ) : walk A (truncated A m) m = 0 := by
  rw [expand_walk,truncated]
  field_simp
  ring

theorem cut_bounds {A : Finset ℕ} {i n : ℕ} (hi : i ≤ n) :
    0 ≤ walk A (truncated A n) i ∧ walk A (truncated A n) i ≤ p (n-1) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [at_end]; simp
  | of_succ i h ih =>
    by_cases e : i ∈ A
    · simpa only [walk,if_pos e] using ih
    · rw [walk,if_neg e] at ih
      have u : (p i:ℝ) ≤ p (n-1) := by exact_mod_cast p_strictMono.monotone (show i ≤ n-1 by omega)
      have l := Nat.cast_nonneg (α:=ℝ) (p i)
      constructor <;> linarith only [ih,l,u]

theorem scaled_cut {A : Finset ℕ} {n d r m : ℕ} (h : Hit n d A) (hi : r+m ≤ n) :
    ∃ z : ℤ, (2:ℝ)^m * |(d:ℝ)*walk A (truncated A (2*n)) r - z| ≤ 1 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(2:ℤ)^(kept A r)*z - (d:ℤ)*closed A r,?_⟩
  rw [expand_walk]
  push_cast
  rw [show (d:ℝ)*(2^(kept A r)*truncated A (2*n)-closed A r) -
    (2^(kept A r)*z - (d:ℝ)*closed A r) =
    2^(kept A r)*(d*truncated A (2*n)-z) by ring,
    abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(kept A r)),← mul_assoc,← pow_add]
  have q := radius_anti (by have := kept_small A r; omega : m+kept A r ≤ n)
  have p : |(d:ℝ)*truncated A (2*n)-z| ≤ radius (m+kept A r) := by
    linarith only [radius_pos n,hz,q]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp p

def originalBlock (r m : ℕ) : ℕ := readWord (fun j => p (r+j)) ∅ m

theorem block_step (r m : ℕ) :
    originalBlock r (m+1) = 2*originalBlock r m + p (r+m) := by
  simp [originalBlock,readWord]

theorem block_walk {A : Finset ℕ} (x : ℝ) (r m : ℕ)
    (clean : ∀ i, r ≤ i → i < r+m → i ∉ A) :
    walk A x (r+m) = 2^m * walk A x r - originalBlock r m := by
  induction m with
  | zero => simp [originalBlock,readWord]
  | succ m ih =>
    rw [← Nat.add_assoc,walk,if_neg (clean _ (by omega) (by omega)),
      ih (fun i a b => clean i a (by omega)),block_step,pow_succ]
    push_cast
    ring

end Zero251
#print axioms Zero251.at_end
#print axioms Zero251.cut_bounds
#print axioms Zero251.scaled_cut
#print axioms Zero251.block_walk
