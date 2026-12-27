import DualMargin

/-!
The remote run is a common starting point. For every multiplier
through the closed bound a visit must occur within 4096 steps.
The argument does not enumerate the multipliers.
-/
noncomputable section
namespace Carry251
open Remote251 Collision251
variable {i a c B k m r : ℕ}

theorem Protected.at_rank (v : Protected (T i) a c B k)
    (p : 0 < m) (l : m ≤ B) (z : ℤ) :
    1 ≤ (2:ℝ)^k*a*|2^i*(m*classicalTotal)-z| := by
  have t := v.separation p l (z-(m:ℤ)*pre i)
  have eq : (m:ℝ)*T i-((z-(m:ℤ)*pre i:ℤ):ℝ)=2^i*(m*classicalTotal)-z := by
    rw [T,← classicalTotal_eq]
    push_cast
    ring
  rwa [eq] at t

theorem Protected.next_visit (v : Protected (T i) a c B k)
    (p : 0 < m) (l : m ≤ B) (s : 2^k*a ≤ 2^r) :
    ∃ u ≤ r, Away ((2:ℝ)^(i+u)*(m*classicalTotal)) := by
  by_contra! b
  have f (u : ℕ) (t : u ≤ r) :
      ∃ z : ℤ, |(2:ℝ)^u*(2^i*(m*classicalTotal))-z| < 1/3 := by
    have q := b u t
    unfold Away at q
    push Not at q
    rw [← mul_assoc,← pow_add,add_comm u i]
    exact q
  obtain ⟨z,g⟩ := block_near f
  have t : (2:ℝ)^k*a ≤ 2^r := by exact_mod_cast s
  exact g.not_ge ((v.at_rank p l z).trans (mul_le_mul_of_nonneg_right t (abs_nonneg _)))

set_option exponentiation.threshold 8192 in
set_option maxRecDepth 8192 in
theorem protected_word :
    ∃ i, InBand i ∧ Protected (T i) multiplier upperInteger (2^1120) 2304 := by
  let i := Nat.count Nat.Prime 1000000029292284271
  have l : Remote251.p i=1000000029292284271 := Nat.nth_count LongRun.union8.prime
  have s : InBand i := by unfold InBand; rw [l]; norm_num
  have h := (LongRun.union8.result i l).2
  refine ⟨i,s,protect (H:=2^63) h
    (by rw [Nat.cast_pow,Nat.cast_ofNat]; exact endpoint_ceiling s) ?_ ?_⟩ <;> decide

set_option exponentiation.threshold 8192 in
theorem whole_range :
    ∃ i, InBand i ∧ ∀ m : ℕ, 0 < m → m ≤ 2^1120 →
       ∃ u ≤ 4096, Away ((2:ℝ)^(i+u)*(m*classicalTotal)) := by
  obtain ⟨i,s,h⟩ := protected_word
  exact ⟨i,s,fun m p l => h.next_visit p l (by decide)⟩

end Carry251
#print axioms Carry251.Protected.at_rank
#print axioms Carry251.Protected.next_visit
#print axioms Carry251.protected_word
#print axioms Carry251.whole_range
