import WitnessArithmetic

/-!
Elementary size constraints on any of the four observed prime
windows. Only a rank interval is needed for the powers of two.
-/
noncomputable section
namespace Collision251
open Remote251

theorem label_spacing (i h : ℕ) : p i+h ≤ p (i+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have t := p_strictMono (Nat.lt_succ_self (i+h))
    rw [← Nat.add_assoc]
    exact (Nat.succ_le_succ ih).trans t

theorem pair_bounds {i j : ℕ} (p₀ : InBand i) (p₁ : InBand j) (l : p i < p j) :
    PairAt j i j ∧ CloseRanks j i j := by
  have v : i < j := p_strictMono.lt_iff_lt.mp l
  have s := label_spacing i (j-i)
  rw [Nat.add_sub_of_le v.le] at s
  have a := p₀.rank.1
  have b := p₀.1
  have c := p₁.2
  norm_num at b
  exact ⟨⟨max_eq_right v.le,by omega,by omega,v.ne⟩,
    ⟨max_eq_right v.le,v.ne,by omega,by omega⟩⟩

theorem InBand.width_cases {n : ℕ} (p : InBand n) :
    width n=216 ∨ width n=220 ∨ width n=224 := by
  obtain ⟨a,b⟩ := p.rank
  have c : n ≠ 0 := by omega
  have l : 53 ≤ n.log2 := (Nat.le_log2 c).mpr (by norm_num; omega)
  have u : n.log2 < 56 := (Nat.log2_lt c).mpr (by norm_num; omega)
  unfold width
  omega

theorem InBand.power_cases {n : ℕ} (s : InBand n) :
    power n=103 ∨ power n=104 := by
  obtain ⟨a,b⟩ := s.rank
  have lo := Nat.mul_le_mul a s.1
  have hi := Nat.mul_le_mul b s.2
  have c : n*p n ≠ 0 := by norm_num at lo; omega
  have l : 113 ≤ (n*p n).log2 := (Nat.le_log2 c).mpr (by norm_num at lo ⊢; omega)
  have u : (n*p n).log2 < 115 := (Nat.log2_lt c).mpr (by norm_num at hi ⊢; omega)
  unfold power
  omega

theorem safe_to_within {n : ℕ} (s : InBand n) {x : ℤ}
    (g : safeNumbers (width n) x) : Within n x := by
  obtain ⟨a,b⟩ := s.rank
  obtain ⟨l,u⟩ := g
  have t : 0 < (2:ℤ)^(width n) := by positivity
  have y : 0 < x := by omega
  have left : (16000000000000000:ℤ) ≤ n := by exact_mod_cast a
  have right : (n:ℤ) ≤ 41125901746842624 := by exact_mod_cast b
  exact ⟨l.trans (by gcongr),(by gcongr : 2*(n:ℤ)*x ≤ 2*41125901746842624*x).trans u⟩

end Collision251
#print axioms Collision251.pair_bounds
#print axioms Collision251.InBand.width_cases
#print axioms Collision251.InBand.power_cases
#print axioms Collision251.safe_to_within
