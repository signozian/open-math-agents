import DiscountBlock

/-!
Three consecutive bounds on offsets from one pivot. The final
estimate uses the rank alone and covers everything beyond the bands.
-/
noncomputable section
namespace Semi251

structure Bands (a : ℕ → ℕ) (n : ℕ) (P : ℝ) where
  k : ℕ
  l : ℕ
  m : ℕ
  D : ℝ
  E : ℝ
  F : ℝ
  dpos : 0 ≤ D
  epos : 0 ≤ E
  fpos : 0 ≤ F
  first : ∀ j < k, |(a (n+j):ℝ)-P| ≤ D
  second : ∀ j < l, |(a (n+k+j):ℝ)-P| ≤ E
  third : ∀ j < m, |(a (n+k+l+j):ℝ)-P| ≤ F

variable {a : ℕ → ℕ} {n : ℕ} {P : ℝ}

def Bands.error (s : Bands a n P) : ℝ :=
  s.D + (s.E + (s.F + (cap (n+s.k+s.l+s.m) + |P|)/2^s.m)/2^s.l)/2^s.k

theorem bound_end (ha : Below a) (i : ℕ) (Q : ℝ) :
    |value a i-Q| ≤ cap i + |Q| := by
  obtain ⟨lo,hi⟩ := enclosed ha i
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg lo]
  exact add_le_add_left hi _

theorem Bands.bound (s : Bands a n P) (ha : Below a) :
    |value a n-P| ≤ s.error := by
  refine (block_distance ha n s.k P s.D s.dpos s.first).trans ?_
  unfold Bands.error
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (block_distance ha _ s.l P s.E s.epos s.second).trans ?_
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (block_distance ha _ s.m P s.F s.fpos s.third).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (bound_end ha _ P) (by positivity))

end Semi251
#print axioms Semi251.Bands.bound
