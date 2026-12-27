import CarryUpdate

/-!
Equality of the measured integer and a gap reference at zero
is possible exactly when the gaps match and the next symbol is
even. The reference may be chosen at a different rank.
-/
noncomputable section
namespace Carry251
open Remote251

variable {Q a t i j : ℕ}

theorem Scale.small_target (h : Scale Q a) (u : t ≤ 4*2^Q)
    (b : i ≤ 16*Q) :
    0 ≤ target Q (a*t) i ∧ 2*target Q (a*t) i < radix Q := by
  unfold target
  refine ⟨by positivity,?_⟩
  rw [← mul_assoc,← mul_assoc,show (2:ℤ)*2=4 by decide]
  exact_mod_cast h.gap_precision u b

theorem Scale.carry_bound (h : Scale Q a) (u : t ≤ 4*2^Q)
    (b : i ≤ 16*Q) :
    -1 ≤ carry Q (a*t) i ∧ carry Q (a*t) i ≤ 1 := by
  have v := score_bound Q (a*t) i
  rw [score_eq] at v
  have w := h.small_target u b
  have p : (0:ℤ) < radix Q := by exact_mod_cast radix_pos Q
  constructor
  · by_contra! small
    have q : carry Q (a*t) i ≤ -2 := by omega
    linarith only [mul_le_mul_of_nonneg_left q p.le,v.2,w.1,p]
  · by_contra! big
    have q : 2 ≤ carry Q (a*t) i := by omega
    linarith only [mul_le_mul_of_nonneg_left q p.le,v.1,w.2]

theorem Scale.zero_iff (h : Scale Q a) (u : t ≤ 4*2^Q) (b : i ≤ 16*Q) :
    carry Q (a*t) i=0 ↔ ¬ Odd (symbol Q (a*t) (i+1)) := by
  have v := h.carry_bound u b
  rw [Nat.odd_iff]
  unfold carry at v ⊢
  rw [mul_assoc] at v ⊢
  omega

theorem Scale.match_iff (h : Scale Q a) (l : 1 ≤ t) (u : t ≤ 4*2^Q)
    (b : i ≤ 16*Q) (c : j ≤ 16*Q) :
    score Q (a*t) i = target Q (a*t) j ↔
      g (i+size Q)=g (j+size Q) ∧ ¬ Odd (symbol Q (a*t) (i+1)) := by
  have m : (0:ℤ)< 2*((a*t:ℕ):ℤ) := by have := h.positive; positivity
  rw [score_eq,← h.zero_iff u b]
  constructor
  · intro e
    have q := h.small_target u b
    have w := h.small_target u c
    have p := h.carry_bound u b
    have z : carry Q (a*t) i=0 := by
      rcases (show carry Q (a*t) i= -1 ∨ carry Q (a*t) i=0 ∨
          carry Q (a*t) i=1 by omega) with v|v|v
      · rw [v] at e; linarith
      · exact v
      · rw [v] at e; linarith
    rw [z,mul_zero,sub_zero] at e
    unfold target at e
    exact ⟨by exact_mod_cast (mul_left_cancel₀ m.ne' e),z⟩
  · rintro ⟨gaps,z⟩
    rw [z,mul_zero,sub_zero,target,target,gaps]

end Carry251
#print axioms Carry251.Scale.small_target
#print axioms Carry251.Scale.carry_bound
#print axioms Carry251.Scale.zero_iff
#print axioms Carry251.Scale.match_iff
