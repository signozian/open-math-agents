import EscapeTable

/-!
With no restriction on the column cut, the finite table criterion
is equivalent to the pinned irrationality assertion.
-/
noncomputable section
namespace Zero251
open Filter Remote251

def ceiling (n d : ℕ) := 1+2*d*cap n

theorem ceiling_strict (n d : ℕ) : d*p (2*n-1) < ceiling n d := by
  have h : (p (2*n):ℝ) ≤ cap n :=
    (sub_nonneg.mp (G_nonneg (2*n))).trans (cap_upper n)
  have a : p (2*n-1) ≤ cap n :=
    (p_strictMono.monotone (Nat.sub_le _ _)).trans (by exact_mod_cast h)
  have q := Nat.mul_le_mul_left d a
  unfold ceiling
  rw [mul_assoc 2]
  omega

theorem ceiling_bound (n d : ℕ) : (d:ℝ)*G n ≤ ceiling n d := by
  have a : G n ≤ (cap n:ℝ) := by
    unfold cap
    push_cast
    have b := (tail_height n).2
    unfold G
    nlinarith [Nat.cast_nonneg (α:=ℝ) (p n),Nat.cast_nonneg (α:=ℝ) n]
  unfold ceiling
  push_cast
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) d),
    show (0:ℝ) ≤ d*cap n by positivity]

theorem escape_start {n d : ℕ} (small : loss n d < margin (d*classicalTotal)/2)
    (x : ℕ) : far n d (ceiling n d) 0 x := by
  have a := away ((d:ℝ)*classicalTotal) ((x:ℤ)+d*p 0)
  push_cast at a
  have b : (x:ℝ)-d*G 0 = -((d:ℝ)*classicalTotal - (x+d*(p 0:ℝ))) := by
    rw [G,T,pre,← classicalTotal_eq]
    push_cast
    ring
  unfold far ceiling
  rw [pow_zero,mul_one,b,abs_neg]
  push_cast
  unfold loss radius at small
  rw [mul_one_div,div_lt_iff₀ (by positivity)] at small
  linarith only [small,mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2^n by positivity)]

theorem pressure_necessary (h : Irrational classicalTotal) : PressureTest := by
  intro d hd
  have y := margin_positive (h.natCast_mul hd.ne')
  obtain ⟨n,pos,c,f⟩ := ((eventually_gt_atTop 0).and
    (((loss_limit d).eventually_lt_const (by norm_num : (0:ℝ)<1/4)).and
    ((loss_limit d).eventually_lt_const (half_pos y)))).exists
  refine ⟨n,_,_,_,_,escape_table pos (ceiling_bound n d) (escape_start f),?_,
    ceiling_strict n d⟩
  unfold loss radius at c
  rw [mul_one_div,div_lt_iff₀ (by positivity)] at c
  have a : (8:ℝ)*d*cap n ≤ 2^n := by linarith only [c]
  exact_mod_cast a

theorem pressure_iff : Irrational total ↔ PressureTest := by
  exact ⟨fun h => pressure_necessary (sufficient (pinned_iff.mp h)),
    fun h => pressure_pinned h⟩

end Zero251
#print axioms Zero251.ceiling_strict
#print axioms Zero251.ceiling_bound
#print axioms Zero251.escape_start
#print axioms Zero251.pressure_necessary
#print axioms Zero251.pressure_iff
