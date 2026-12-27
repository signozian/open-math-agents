import CertifiedHit

/-!
Control the unobserved continuation. The first 64 terms have a
common prime ceiling, after which the quadratic bound suffices.
-/
noncomputable section
namespace Collision251
open Remote251 Zero251

theorem label_ceiling {i : ℕ} (s : i ≤ 42000000000000000) :
    p i < 2^62 := by
  by_contra! g
  have v := rank_bound (t:=62) (by norm_num) g
  norm_num at v
  omega

theorem word_ceiling (i k : ℕ) (s : i+k ≤ 42000000000000000) :
    word i k ≤ (2:ℤ)^k*2^62-2^62 := by
  induction k with
  | zero => simp [word,Info251.horner]
  | succ k ih =>
    have p : (p (i+k):ℤ) < 2^62 := by
      exact_mod_cast label_ceiling (show i+k ≤ 42000000000000000 by omega)
    rw [append_word,pow_succ]
    linarith only [ih (by omega),p]

theorem endpoint_ceiling {i : ℕ} (s : InBand i) :
    T (i+2304) ≤ (2:ℝ)^63 := by
  let j := i+2304
  have u := s.rank.2
  have l : j+64 ≤ 42000000000000000 := by unfold j; omega
  have a : (word j 64:ℝ) ≤ (2:ℝ)^64*2^62-2^62 := by exact_mod_cast word_ceiling j 64 l
  have k : ((j+64:ℕ):ℝ)+2 ≤ 42000000000000002 := by exact_mod_cast (show j+64+2 ≤ 42000000000000002 by omega)
  have w := (tail_height (j+64)).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) k 2) (by norm_num))
  change T j ≤ (2:ℝ)^63
  linarith only [word_tail j 64,a,w]

end Collision251
#print axioms Collision251.label_ceiling
#print axioms Collision251.word_ceiling
#print axioms Collision251.endpoint_ceiling
