import LatticeColumns

/-!
A finite strip transfers its initial denominator budget to the
precision of its other end. The explicit price is independent
of the unknown denominator of the limiting sum.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

variable {n j : ℕ} {c d : Point}

theorem tracked_error (a : c.tracks n) :
    (2:ℝ)^n*c.q*|classicalTotal-c.value| ≤ 16*cap n+1 := by
  have v := a.2
  rw [← c.cancel,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c.q),
    ← mul_assoc] at v
  have k := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast basic_price n :
      (2:ℝ)^n ≤ lengthAt n) (Nat.cast_nonneg (α:=ℝ) c.q))
    (abs_nonneg _)).trans v
  have b : (2:ℝ)^n*c.q ≤ 16*2^(2*n) := by
    have e := mul_le_mul_of_nonneg_left (by exact_mod_cast a.1 :
      (c.q:ℝ) ≤ 16*2^n) (show (0:ℝ) ≤ 2^n by positivity)
    rw [two_mul,pow_add]
    linarith only [e]
  have p := mul_le_mul_of_nonneg_right b (abs_nonneg (classicalTotal-refSum n))
  rw [abs_of_nonneg (sub_nonneg.mpr (ref_limits n).2),mul_assoc (16:ℝ),original_length] at p
  have z := mul_le_mul_of_nonneg_left (abs_sub_le classicalTotal (refSum n) c.value)
    (show (0:ℝ) ≤ (2:ℝ)^n*c.q by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr (ref_limits n).2)] at z
  linarith only [p,z,k,cap_upper n]

theorem expense_at_end (h : d.tracks j) (e : c.value = d.value) (l : c.q ≤ d.q) :
    (2:ℝ)^j*|(c.q:ℝ)*classicalTotal-c.a| ≤ 16*cap j+1 := by
  rw [← c.cancel,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) c.q),
    ← mul_assoc,e]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast l : (c.q:ℝ) ≤ d.q) (by positivity))
    (abs_nonneg _)).trans (tracked_error h)

theorem long_strip_price (h : 1000000000000 ≤ n) (l : n+2 < j)
    (b : budget n < 2^(j-n)) (v : ∀ i, n ≤ i → i ≤ j → ¬observed i) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 16*2^(n+1) ∧
      ∃ z : ℤ, 2^(j-1)*|(q:ℝ)*classicalTotal-z| ≤ 16*cap (j-1)+1 := by
  obtain ⟨y,a⟩ := frozen_window h l b v
  obtain ⟨r,p,x⟩ := a (n+1) (by omega) (by omega)
  obtain ⟨s,t,w⟩ := a (j-1) (by omega) (by omega)
  rcases le_total r.q s.q with m|m
  · exact ⟨r.q,r.pos,p.1,r.a,expense_at_end t (x.trans w.symm) m⟩
  exact ⟨s.q,s.pos,m.trans p.1,s.a,expense_at_end t rfl le_rfl⟩

end Projective251
#print axioms Projective251.tracked_error
#print axioms Projective251.expense_at_end
#print axioms Projective251.long_strip_price
