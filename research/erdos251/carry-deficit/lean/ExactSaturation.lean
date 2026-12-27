import ZeroScores

/-!
An exact rational point forces equality with the reference,
simultaneously for every interval in the row. The multiplier
can include an arbitrary further positive integer.
-/
noncomputable section
namespace Carry251
open Remote251 Finset
open Classical

variable {Q a r : ℕ}

theorem Scale.no_missing (h : Scale Q a) {z : ℤ}
    (e : (a:ℝ)*classicalTotal=z) {i : ℕ} (b : i+1 ≤ 16*Q) : missing Q a i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t p
  obtain ⟨u,o⟩ := mem_filter.mp p
  have v : ((a*t:ℕ):ℝ)*classicalTotal=((t*z:ℤ):ℝ) := by
    push_cast
    rw [← e]
    ring
  have s := h.grid (mem_Icc.mp u).2 b v
  rw [Nat.odd_iff] at o
  omega

theorem Scale.saturated (h : Scale Q a) {z : ℤ}
    (w : Window Q r) (e : (a:ℝ)*classicalTotal=z) :
    observed Q a r=baseline Q r := by
  rw [h.observed_sum w]
  calc
    _ = ∑ _v ∈ twins Q r, (menu Q).card := by
      refine sum_congr rfl (fun v k => ?_)
      have u := w.right (mem_product.mp (mem_filter.mp k).1).1
      rw [h.no_missing e u,card_empty,Nat.sub_zero]
    _ = baseline Q r := by rw [sum_const,smul_eq_mul,baseline]

theorem cleared_factor {q : ℚ} (eq : classicalTotal=(q:ℝ))
    (u : 2^q.den.factorial ≤ Q) (v : factor Q ∣ a) :
    ∃ z : ℤ, (a:ℝ)*classicalTotal=z := by
  obtain ⟨m,p⟩ := (divides_factor q.den_pos u).trans v
  refine ⟨m*q.num,?_⟩
  rw [p,eq,Rat.cast_def]
  push_cast
  field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]

theorem rational_saturation {q : ℚ} (eq : classicalTotal=(q:ℝ))
    (u : 2^q.den.factorial ≤ Q) (h : Scale Q a)
    (v : factor Q ∣ a) (w : Window Q r) : observed Q a r=baseline Q r := by
  obtain ⟨_,e⟩ := cleared_factor eq u v
  exact h.saturated w e

end Carry251
#print axioms Carry251.Scale.no_missing
#print axioms Carry251.Scale.saturated
#print axioms Carry251.cleared_factor
#print axioms Carry251.rational_saturation
