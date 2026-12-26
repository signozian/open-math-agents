import ThreeBands

/-!
Place a prescribed binary word strictly inside its interval, with a
quarter on each side left for the unobserved part of the infinite sum.
-/
noncomputable section
namespace Semi251

def Inner (x : ℝ) (n r h : ℕ) : Prop := ∃ z : ℤ,
  (h:ℝ)+1/4 ≤ 2^r*(2^n*x-z) ∧ 2^r*(2^n*x-z) ≤ (h:ℝ)+3/4

structure Layout (a : ℕ → ℕ) (n r h : ℕ) where
  b : ℕ
  c : ℕ
  P : ℝ
  bands : Bands a (n+b) P
  code : ∀ i < b, a (n+i) ≡ c [MOD 2^(i+1)]
  centre : 2^r * (P-c) = 2^b * ((h:ℝ)+1/2)
  budget : 4 * 2^r * bands.error ≤ 2^b

theorem interval (x y P : ℝ) (b c n r h : ℕ) (z : ℤ)
    (he : (2:ℝ)^b*(2^n*x-z) = y-c)
    (hp : 2^r*(P-c) = 2^b*((h:ℝ)+1/2))
    (err : 4*2^r*|y-P| ≤ 2^b) :
    (h:ℝ)+1/4 ≤ 2^r*(2^n*x-z) ∧ 2^r*(2^n*x-z) ≤ (h:ℝ)+3/4 := by
  have fac : (0:ℝ) ≤ 4*2^r := by positivity
  have lo := (mul_le_mul_of_nonneg_left (neg_le_abs (y-P)) fac).trans err
  have hi := (mul_le_mul_of_nonneg_left (le_abs_self (y-P)) fac).trans err
  have scale : (0:ℝ) < 4*2^b := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ scale).mp
    linear_combination lo - 4*2^r * he - 4 * hp
  · apply (mul_le_mul_iff_right₀ scale).mp
    linear_combination hi + 4*2^r * he + 4 * hp

theorem Layout.read {a : ℕ → ℕ} {n r h : ℕ} (s : Layout a n r h)
    (ha : Below a) : Inner (value a 0) n r h := by
  obtain ⟨u,hu⟩ := shift_integer ha n
  obtain ⟨v,hv⟩ := coded ha n s.b s.c s.code
  refine ⟨u+v,interval _ (value a (n+s.b)) s.P s.b s.c n r h _ ?_ s.centre ?_⟩
  · rw [Int.cast_add,← sub_sub,hu,hv]
  · exact (mul_le_mul_of_nonneg_left (s.bands.bound ha) (by positivity)).trans s.budget

end Semi251
#print axioms Semi251.interval
#print axioms Semi251.Layout.read
