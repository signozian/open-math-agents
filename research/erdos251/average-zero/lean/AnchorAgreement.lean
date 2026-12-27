import AnchorStrip

/-!
At a low cost the fixed run imposes a large odd part and a
single rational marker at each observed scale.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def locked (i : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, fresh A i 8192

variable {n i k : ℕ} {A E : Finset ℕ}

set_option exponentiation.threshold 8192 in
theorem far_below {x : ℝ} (a : (2:ℝ)^8192*x ≤ 2^130) (u : k+131 ≤ 8192) :
    (2:ℝ)^k*x < 1 := by
  by_contra! g
  have s := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u
  have p : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) g) (by positivity)
  rw [pow_add] at s
  have z := mul_le_mul_of_nonneg_right s p.le
  linarith only [z,a,mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ 2^131)]

theorem anchor_kept (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : first n A ≤ 2^k) (l : (paid n A).card ≤ 172032) :
    twos n A ≤ kept A i := by
  obtain ⟨a,g⟩ := s.1.rank
  have t := keep_many (A:=A) (by omega : 32 ≤ n) (by omega : i ≤ n)
    (show 1048576+0 ≤ i-0 by omega) l
  have u : 2^twos n A ≤ first n A :=
    Nat.le_of_dvd (first_pos _ _) (by rw [(core_spec n A).2]; exact dvd_mul_right _ _)
  have w : twos n A ≤ k := by
    by_contra! h
    exact (u.trans b).not_gt (Nat.pow_lt_pow_right (by decide) h)
  omega

set_option exponentiation.threshold 8192 in
theorem anchor_denominator (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : first n A ≤ 2^k) (l : (paid n A).card ≤ 172032)
    (v : fresh A i 8192) : 2^1120 < core n A := by
  by_contra! le
  obtain ⟨z,eq⟩ := node_core (anchor_kept s hn r b l)
  have t := s.2 _ (core_pos _ _) le z
  rw [← eq,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm] at t
  have q := mul_le_mul_of_nonneg_right (by exact_mod_cast le : (core n A:ℝ) ≤ 2^1120)
    (abs_nonneg (node n A i-T i))
  have w := t.trans (mul_le_mul_of_nonneg_left q (by positivity))
  rw [← mul_assoc,← pow_add] at w
  exact w.not_gt (far_below (near_anchor s hn v l) (by decide))

set_option exponentiation.threshold 8192 in
theorem anchor_agree (s : Anchor i) (hn : 42000000000000000 ≤ n)
    (r : k ≤ 2048) (b : first n A ≤ 2^k) (d : first n E ≤ 2^k)
    (a : (paid n A).card ≤ 172032) (e : (paid n E).card ≤ 172032)
    (x : fresh A i 8192) (y : fresh E i 8192) :
    node n A i = node n E i := by
  have u := abs_sub_le (node n A i) (T i) (node n E i)
  rw [abs_sub_comm (T i)] at u
  have w : (2:ℝ)^8192 * (|node n A i-node n E i|/2) ≤ 2^130 := by
    linarith only [near_anchor s hn x a,near_anchor s hn y e,
      mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 2^8192)]
  have t := far_below (k:=2*k+1) w (by omega)
  apply cleared_product (node_first _ _ _) (node_first _ _ _) (first_pos n A) (first_pos n E)
  have v : (first n A:ℝ)*first n E ≤ 2^(2*k) := by
    rw [two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul b d
  rw [pow_succ] at t
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right v (abs_nonneg _)) (by linarith only [t])

end Average251
#print axioms Average251.far_below
#print axioms Average251.anchor_kept
#print axioms Average251.anchor_denominator
#print axioms Average251.anchor_agree
