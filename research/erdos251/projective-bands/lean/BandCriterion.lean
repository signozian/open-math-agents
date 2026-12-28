import BandHeight

/-!
A cofinal positive test with one unedited finite series at each
scale. Neither direction uses prime-word coverage or a numerical
survey. The remaining assertion is Repeated.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

open Filter

variable {n d m : ℕ}

theorem grid_blocks (p : 0 < d) (c : clears d classicalTotal)
    (b : 16*d*(sizeAt n)^4*cap n ≤ 2^n)
    (l : lengthAt n ≤ m) (u : m < 2*lengthAt n) : ¬Hit n m ∅ := by
  rintro ⟨a,v⟩
  change |(m:ℝ)*refSum n-a| ≤ radius n/8 at v
  have e := inner_shift l
  have a₁ : 0 < (m:ℝ)*classicalTotal-a := by linarith only [e,(abs_le.mp v).1]
  have a₂ : (m:ℝ)*classicalTotal-a < 2*m*(classicalTotal-refSum n) := by
    linarith only [e,(abs_le.mp v).2]
  have w : clears d ((m:ℝ)*classicalTotal-a) := by
    obtain ⟨z,q⟩ := c
    refine ⟨m*z-d*a,?_⟩
    push_cast
    rw [mul_sub,mul_left_comm,q]
  have r := w.spacing p a₁
  have k := mul_lt_mul_of_pos_left a₂ (Nat.cast_pos.mpr p : (0:ℝ)<d)
  linarith only [r,k,outer_shift u b]

theorem rational_stop (p : 0 < d) (c : clears d classicalTotal) :
    ∀ᶠ n : ℕ in atTop, ¬observed n := by
  filter_upwards [band_budget d] with n b
  rintro ⟨m,u,x⟩
  obtain ⟨a,r⟩ := mem_Ico.mp u
  exact grid_blocks p c b a r x

theorem positive_irrational (s : Repeated) : Irrational classicalTotal := by
  by_contra h
  obtain ⟨q,e⟩ := exists_rat_of_not_irrational h
  have c : clears q.den classicalTotal := by
    refine ⟨q.num,?_⟩
    rw [e,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  obtain ⟨N,r⟩ := eventually_atTop.mp (rational_stop q.den_pos c)
  obtain ⟨n,l,v⟩ := s N
  exact r n l v

theorem pinned_band_iff : (type_of% @Erdos251.erdos_251) ↔ Repeated :=
  pinned_origin.trans ⟨positive_exit,positive_irrational⟩

end Projective251
#print axioms Projective251.grid_blocks
#print axioms Projective251.rational_stop
#print axioms Projective251.positive_irrational
#print axioms Projective251.pinned_band_iff
