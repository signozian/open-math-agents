import DiscountTail

/-!
Vary just the value inserted into a gap. Distinct odd residues give
different digit blocks, regardless of all the common entries.
-/
noncomputable section
namespace Semi251

theorem one_change {a b : ℕ → ℕ} (ha : Below a) (hb : Below b) (j : ℕ)
    (same : ∀ i, i ≠ j → a i = b i) :
    (2:ℝ)^(j+1) * (value a 0 - value b 0) = (a j:ℝ) - b j := by
  unfold value
  rw [← (converges ha 0).tsum_sub (converges hb 0)]
  have e (i : ℕ) (ne : i ≠ j) : term a 0 i - term b 0 i = 0 := by
    simp [term,same i ne]
  rw [tsum_eq_single j e]
  simp only [term,Nat.zero_add]
  field_simp

theorem cell (l u v : ℕ) (x y : ℝ) (w : ℤ)
    (odd : u ≡ v [MOD 2])
    (he : (2:ℝ)^(l+1)*(x-y) = (u:ℝ)-v)
    (close : |2^l*(x-y-w)| < 1) :
    u ≡ v [MOD 2^(l+1)] := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp odd
  have cast := congrArg (fun a : ℤ => (a:ℝ)) ht
  push_cast at cast
  have eq : 2^l*(x-y-w) = (((-t-2^l*w):ℤ):ℝ) := by
    push_cast
    rw [pow_succ] at he
    linear_combination he/2 - cast/2
  rw [eq,abs_lt] at close
  have low : (-1:ℤ) < -t-2^l*w := by exact_mod_cast close.1
  have hi : -t-2^l*w < (1:ℤ) := by exact_mod_cast close.2
  have ht' : t = -(2^l*w) := by omega
  refine Nat.modEq_iff_dvd.mpr ⟨-w, ?_⟩
  rw [ht,ht']
  push_cast
  ring

theorem residue_required {a b : ℕ → ℕ} (ha : Below a) (hb : Below b)
    (i l : ℕ) (w : ℤ)
    (same : ∀ j, j ≠ i+l → a j = b j)
    (odd : a (i+l) ≡ b (i+l) [MOD 2])
    (close : |2^l*(2^i*value a 0-2^i*value b 0-w)| < 1) :
    a (i+l) ≡ b (i+l) [MOD 2^(l+1)] := by
  apply cell l _ _ _ _ w odd _ close
  rw [← mul_sub,← mul_assoc,← pow_add,show l+1+i=i+l+1 by omega]
  exact one_change ha hb (i+l) same

end Semi251
#print axioms Semi251.one_change
#print axioms Semi251.residue_required
