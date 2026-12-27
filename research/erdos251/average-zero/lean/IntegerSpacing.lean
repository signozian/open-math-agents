import OddCore

/-!
Integer spacing after a common multiplier. A dyadic difference
cancels every odd factor in its other clearing multiplier.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

variable {b d i j : ℕ} {x y R : ℝ}

theorem clears.sub (g : clears b y) (h : clears b x) : clears b (y-x) := by
  obtain ⟨a,u⟩ := g
  obtain ⟨c,v⟩ := h
  exact ⟨a-c,by rw [mul_sub,u,v,Int.cast_sub]⟩

theorem clears.spacing (g : clears b x) (p : 0 < b)
    (v : 0 < x) : 1 ≤ (b:ℝ)*x := by
  obtain ⟨a,u⟩ := g
  have z : (0:ℝ)<a := u ▸ mul_pos (Nat.cast_pos.mpr p) v
  have w : (0:ℤ)<a := by exact_mod_cast z
  rw [u]
  exact_mod_cast (show (1:ℤ) ≤ a by omega)

theorem cleared_equal (g : clears b x) (h : clears b y)
    (p : 0 < b) (u : (b:ℝ)*|x-y|<1) : x=y := by
  rcases lt_trichotomy x y with l|e|l
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr l)] at u
    exact False.elim (u.not_ge ((h.sub g).spacing p (sub_pos.mpr l)))
  · exact e
  · rw [abs_of_pos (sub_pos.mpr l)] at u
    exact False.elim (u.not_ge ((g.sub h).spacing p (sub_pos.mpr l)))

theorem combined_clear (g : clears b x) (h : clears d y) :
    clears (b*d) (y-x) :=
  (h.scale (dvd_mul_left d b)).sub (g.scale (dvd_mul_right b d))

theorem cleared_product (g : clears b x) (h : clears d y)
    (p : 0 < b) (q : 0 < d) (u : (b:ℝ)*d*|x-y|<1) : x=y := by
  apply cleared_equal (g.scale (dvd_mul_right b d)) (h.scale (dvd_mul_left d b))
    (Nat.mul_pos p q)
  rwa [Nat.cast_mul]

theorem clean_power (o : Odd d) (c : clears (2^i*d) x)
    (e : clears (2^j) x) : clears (2^i) x := by
  obtain ⟨a,h⟩ := c
  obtain ⟨z,u⟩ := e
  push_cast at h u
  have l : (d:ℝ)*(2^i*z) = 2^j*(a:ℝ) := by
    rw [← u,← h]
    ring
  have eq : (d:ℤ)*((2:ℤ)^i*z) = 2^j*a := by exact_mod_cast l
  obtain ⟨m,w⟩ := odd_cancel o eq
  have v : (2:ℝ)^i*z = 2^j*(m:ℝ) := by exact_mod_cast w
  refine ⟨m,?_⟩
  push_cast
  apply mul_left_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity)
  rw [← v,← u]
  ring

theorem clears.far (g : clears b (y-x)) (p : 0 < b) (s : (b:ℝ) ≤ R)
    (a : x < y) : 1 ≤ R*(y-x) :=
  (g.spacing p (sub_pos.mpr a)).trans
    (mul_le_mul_of_nonneg_right s (sub_nonneg.mpr a.le))

end Average251
#print axioms Average251.cleared_equal
#print axioms Average251.cleared_product
#print axioms Average251.clean_power
#print axioms Average251.clears.far
