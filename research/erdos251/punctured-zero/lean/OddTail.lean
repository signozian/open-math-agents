import StableOrder

/-!
Identify the stable denominator for an arbitrary reduced rational
representation of the original real. The power of two only changes
the starting index.
-/
noncomputable section
namespace Info251
open Remote251

theorem rational_tail {q : ℚ} (eq : classicalTotal = (q:ℝ)) {e D : ℕ}
    (fact : q.den = 2^e*D) : Reduced D (T e) := by
  have pos : 0 < D := by
    have p := q.den_pos
    rw [fact] at p
    exact Nat.pos_of_mul_pos_left p
  have co : IsCoprime (D:ℤ) q.num := by
    apply q.isCoprime_num_den.symm.of_isCoprime_of_dvd_left
    have hv : D ∣ q.den := fact.symm ▸ dvd_mul_left _ _
    exact_mod_cast hv
  refine ⟨pos,q.num - D*(pre e:ℤ),?_,IsCoprime.sub_mul_left_right_iff.mpr co⟩
  rw [T,← classicalTotal_eq,eq,Rat.cast_def,fact]
  push_cast
  field_simp

theorem stable_denominator {q : ℚ} (eq : classicalTotal = (q:ℝ)) :
    ∃ e D : ℕ, q.den = 2^e*D ∧ Nat.Coprime 2 D ∧
      (∀ j ≥ e, Reduced D (T j)) ∧
      (∀ j ≥ e, ∀ h : ℕ, (∃ z : ℤ, joined j h z = classicalTotal) ↔
        (D:ℤ) ∣ 2^h-1) := by
  obtain ⟨e,D,od,fact⟩ := Nat.exists_eq_two_pow_mul_odd q.den_nz
  have c := Nat.coprime_two_left.mpr od
  have t := rational_tail eq fact
  exact ⟨e,D,fact,c,fun _ l => t.later c l,fun _ l _ => integer_extension t c l⟩

theorem collapse_bound {i h : ℕ} (hi : 0 < i) (len : h ≤ i) :
    |collapse i h| ≤ (3:ℝ)*Zero251.cap (3*i) := by
  have step (k : ℕ) (hk : k ≤ 6*i) : T k ≤ Zero251.cap (3*i) := by
    apply le_trans (Zero251.tail_height k).2
    unfold Zero251.cap
    push_cast
    gcongr
    linarith only [show (k:ℝ) ≤ 6*i by exact_mod_cast hk]
  rw [collapse,abs_le]
  constructor <;> linarith only [step i (by omega),step (i+1+h) (by omega),
    (Zero251.tail_height i).1,(Zero251.tail_height (i+1+h)).1]

end Info251
#print axioms Info251.rational_tail
#print axioms Info251.stable_denominator
#print axioms Info251.collapse_bound
