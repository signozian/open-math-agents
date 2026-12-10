import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Residues of dyadic words whose starting heights agree modulo one. -/

namespace PhaseArc

/-- Subtracting a number in [0,t] moves the floor by an integer from 0 to t. -/
theorem floor_drop {x h : ℝ} {t : ℤ} (hh : 0 ≤ h) (ht : h ≤ t) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ t ∧ ⌊x-h⌋ = ⌊x⌋-j := by
  have up := Int.floor_mono (show x-h ≤ x by linarith)
  have down := Int.floor_mono (show x-(t:ℝ) ≤ x-h by linarith)
  rw [Int.floor_sub_intCast] at down
  exact ⟨⌊x⌋-⌊x-h⌋, by omega, by omega, by omega⟩

/-- All real starts in the same phase have one common interval of at most t+1 residues. -/
theorem shared_arc {base x h : ℝ} {q t : ℤ}
    (phase : ∃ z : ℤ, x=base+z) (hh : 0 ≤ h) (ht : h ≤ t) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ t ∧ ⌊q*x-h⌋ ≡ ⌊q*base⌋-j [ZMOD q] := by
  obtain ⟨z,hz⟩ := phase
  obtain ⟨j,hj,hjt,hfloor⟩ := floor_drop (x := (q:ℝ)*x) hh ht
  refine ⟨j,hj,hjt,Int.modEq_iff_dvd.mpr ⟨-z, ?_⟩⟩
  rw [hfloor,hz,mul_add,← Int.cast_mul,Int.floor_add_intCast]
  ring

/-- Integer division of the observed word gives the same residues exactly.
The finite carry identity has left side word plus terminal height. -/
theorem word_arc {base x terminal : ℝ} {W : ℤ} {s q t : ℕ}
    (hs : 0 < s) (phase : ∃ z : ℤ, x=base+z)
    (h₀ : 0 ≤ terminal) (ht : terminal ≤ (t:ℝ)*s)
    (identity : (W:ℝ)+terminal = ((s:ℝ)*q)*x) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ (t:ℤ) ∧ W/(s:ℤ) ≡ ⌊(q:ℝ)*base⌋-j [ZMOD (q:ℤ)] := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hc : (W:ℝ)/(s:ℝ) = (q:ℝ)*x-terminal/s := by
    field_simp
    linear_combination identity
  have h := shared_arc (q := (q:ℤ)) (t := (t:ℤ)) phase
    (div_nonneg h₀ hs'.le) ((div_le_iff₀ hs').mpr (by exact_mod_cast ht))
  push_cast at h
  rw [← hc,Int.floor_div_natCast,Int.floor_intCast] at h
  exact h

/-- At modulus four, heights ending at most s contribute only two adjacent codes. -/
theorem two_codes {base x terminal : ℝ} {W : ℤ} {s : ℕ}
    (hs : 0 < s) (phase : ∃ z : ℤ, x=base+z)
    (h₀ : 0 ≤ terminal) (ht : terminal ≤ s)
    (identity : (W:ℝ)+terminal = ((s:ℝ)*4)*x) :
    W/(s:ℤ) ≡ ⌊4*base⌋ [ZMOD 4] ∨ W/(s:ℤ) ≡ ⌊4*base⌋-1 [ZMOD 4] := by
  obtain ⟨j,hj,hj',h⟩ := word_arc (t := 1) (q := 4) hs phase h₀
    (by simpa only [Nat.cast_one,one_mul] using ht) (by exact_mod_cast identity)
  norm_num at hj' h
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr h

#print axioms PhaseArc.floor_drop
#print axioms PhaseArc.shared_arc
#print axioms PhaseArc.word_arc
#print axioms PhaseArc.two_codes

end PhaseArc
