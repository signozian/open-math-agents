import Measurement

/-!
The prime block occurs after sufficiently many keeps to remove
every power of two in a candidate denominator. Its certificate
therefore charges the odd part alone.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {n k j : ℕ} {A E : Finset ℕ}

def usesBlock (j t : ℕ) (A : Finset ℕ) :=
  fresh A (start j) 14720 ∧ kept A (start j) = t

theorem low_paid (hn : 2^32 ≤ n) (s : A ⊆ range n) (c : cost (refSum n) A ≤ 10752) :
    (paid n A).card ≤ 172032 := paid_card (by omega) s c

theorem past_twos (hn : 2^32 ≤ n) (q : k ≤ 14592) (b : first n A ≤ 2^k)
    (jv : j ∈ strips) (l : (paid n A).card ≤ 172032) :
    twos n A ≤ kept A (start j) := by
  obtain ⟨a,g⟩ := ends jv
  have t := keep_many (A:=A) (by omega : 32 ≤ n) (by omega : start j ≤ n)
    (show 1048576+0 ≤ start j-0 by omega) l
  have u : 2^twos n A ≤ first n A :=
    Nat.le_of_dvd (first_pos _ _) (by rw [(core_spec n A).2]; exact dvd_mul_right _ _)
  have w : twos n A ≤ k := by
    by_contra! h
    exact (u.trans b).not_gt (Nat.pow_lt_pow_right (by decide) h)
  omega

theorem large_core (g : Measured) (hn : 2^32 ≤ n) (q : k ≤ 14592)
    (b : first n A ≤ 2^k) (s : A ⊆ range n)
    (c : cost (refSum n) A ≤ 10752) : 2^7296 < core n A := by
  obtain ⟨j,hj,f⟩ := light_strip g hn s c
  obtain ⟨_,v,_⟩ := g
  have h := low_paid hn s c
  have w := near_fresh hn (show start j+14720 ≤ 2^32 by have := (ends hj).2;omega) h f
  apply guard_excludes (core_pos n A) (node_core (past_twos hn q b hj h)) (v j hj)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  exact le_trans w (pow_le_pow_right₀ (by norm_num) (by decide : 75 ≤ 80))

theorem match_block (hn : 2^32 ≤ n) (q : k ≤ 14592) (jv : j ∈ strips)
    (b : first n A ≤ 2^k) (d : first n E ≤ 2^k)
    (a : (paid n A).card ≤ 172032) (e : (paid n E).card ≤ 172032)
    (x : fresh A (start j) 14720) (y : fresh E (start j) 14720)
    (eq : core n A = core n E) :
    node n A (start j) = node n E (start j) := by
  have l : start j+14720 ≤ 2^32 := by have := (ends jv).2;omega
  have u := node_core (past_twos hn q b jv a)
  rw [eq] at u
  apply cleared_equal u (node_core (past_twos hn q d jv e)) (core_pos n E)
  have t := strip_small (near_fresh hn l a x) (near_fresh hn l e y)
    (show k+77 ≤ 14720 by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (core_le n E).trans d : (core n E:ℝ) ≤ 2^k)
    (abs_nonneg _)) t

end Average251
#print axioms Average251.past_twos
#print axioms Average251.large_core
#print axioms Average251.match_block
