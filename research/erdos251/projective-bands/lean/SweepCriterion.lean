import EveryPhase

/-!
An equivalence to visiting every translated arc on every
translated long band, for each of the two multiplier parities.
No numerical hypothesis is used in this equivalence.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

open Filter

variable {n d : ℕ}

theorem tracking_exit (g : Irrational classicalTotal) (N : ℕ) :
    ∃ n ≥ N, ¬∃ c : Point, c.tracks n := by
  by_contra! no
  have v (n : ℕ) : ∃ c : Point, c.tracks (max n N) := no _ (le_max_right _ _)
  choose f r using v
  have y : Tracked f (max N 1000000000000) := by
    refine ⟨by omega,fun n a => ?_⟩
    simpa only [max_eq_left (by omega : N ≤ n)] using r n
  exact y.excludes g

theorem blocked_center (p : 0 < d) (c : clears d classicalTotal)
    (q : d ≤ 2^n) (f : 16*d*(sizeAt n)^4*cap n ≤ 2^n) : ¬Sweep n := by
  intro h
  obtain ⟨m,a,_,z,v⟩ := h 0 (1/(2*d)) 0
  have l : m < 2*lengthAt n := by simpa only [zero_add] using (mem_Ico.mp a).2
  have b := outer_shift l f
  have y := (mul_le_mul_of_nonneg_right (by exact_mod_cast q : (d:ℝ) ≤ 2^n)
    (radius_pos n).le).trans (radial n).le
  have e : (d:ℝ)*(1/(2*d)) = 1/2 := by field_simp
  have w := mul_le_mul_of_nonneg_left (abs_le.mp v).1 (Nat.cast_nonneg (α:=ℝ) d)
  have u := mul_le_mul_of_nonneg_left (abs_le.mp v).2 (Nat.cast_nonneg (α:=ℝ) d)
  have x : 0 < (d:ℝ)*(m*classicalTotal-z) := by
    have r := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) m))
      (sub_nonneg.mpr (ref_limits n).2)
    linarith only [r,w,e,y]
  have s : clears d (m*classicalTotal-z) := by
    obtain ⟨i,t⟩ := c
    refine ⟨m*i-d*z,?_⟩
    push_cast
    rw [mul_sub,mul_left_comm,t]
  have k := s.spacing p (pos_of_mul_pos_right x (Nat.cast_nonneg _))
  linarith only [k,u,b,e,y]

theorem sweep_iff : (type_of% @Erdos251.erdos_251) ↔ ∀ N : ℕ, ∃ n ≥ N, Sweep n := by
  rw [pinned_origin]
  constructor
  · intro g N
    obtain ⟨i,p,q⟩ := tracking_exit g N
    exact ⟨i,p,sweeping q⟩
  intro h
  by_contra g
  obtain ⟨r,x⟩ := exists_rat_of_not_irrational g
  have c : clears r.den classicalTotal := by
    refine ⟨r.num,?_⟩
    rw [x,Rat.cast_def]
    field_simp [show (r.den:ℝ) ≠ 0 by exact_mod_cast r.den_nz]
  obtain ⟨N,b⟩ := eventually_atTop.mp (band_budget r.den)
  obtain ⟨i,l,w⟩ := h (N+r.den)
  exact blocked_center r.den_pos c (by have := Nat.lt_two_pow_self (n:=i);omega)
    (b i (by omega)) w

end Projective251
#print axioms Projective251.tracking_exit
#print axioms Projective251.blocked_center
#print axioms Projective251.sweep_iff
