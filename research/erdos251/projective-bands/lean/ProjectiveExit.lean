import FramePropagation

/-!
The only possible tracking sequence stabilizes at the true
series. This gives the positive band observation at arbitrarily
large indices when the series is irrational.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

open Filter

def Repeated : Prop := ∀ N : ℕ, ∃ n ≥ N, observed n

variable {n N : ℕ} {f : ℕ → Point}

theorem unedited_near (h : 4*cap n ≤ 2^n) :
    (2:ℝ)^n*|classicalTotal-refSum n| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (ref_limits _).2)]
  have e := original_length n
  rw [show (2:ℝ)^(2*n) = 2^n*2^n by rw [← pow_add,two_mul]] at e
  have b : (4:ℝ)*cap n ≤ 2^n := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^n)
  linarith only [e,b,cap_upper n,tail_two (2*n)]

theorem Tracked.limit (h : Tracked f N) : classicalTotal = (f (N+1)).value := by
  by_contra ne
  let x := (f (N+1)).value
  have p : 0 < |classicalTotal-x| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨k,s⟩ := exists_nat_gt (2/|classicalTotal-x|)
  obtain ⟨L,b⟩ := eventually_atTop.mp (eventual_height (by decide : 0 < 1))
  let i := k+L+N+1
  have e : k < i := by unfold i;omega
  have z : (k:ℝ) < 2^i := by exact_mod_cast e.trans Nat.lt_two_pow_self
  have u := (div_lt_iff₀ p).mp (s.trans z)
  have a := Point.close (h.ok i (by unfold i;omega))
  rw [h.constant (by unfold i;omega : N+1 ≤ i)] at a
  change (2:ℝ)^i*|refSum i-x| ≤ 1 at a
  have y := mul_le_mul_of_nonneg_left (abs_sub_le classicalTotal (refSum i) x)
    (by positivity : (0:ℝ) ≤ 2^i)
  linarith only [u,y,a,unedited_near (b i (by unfold i;omega)).2.2]

theorem Tracked.excludes (h : Tracked f N) (g : Irrational classicalTotal) : False := by
  let c := f (N+1)
  have a : (c.q:ℝ)*classicalTotal = c.a := by rw [h.limit];exact c.cancel
  exact (g.natCast_mul c.pos.ne').ne_int _ a

theorem positive_exit (g : Irrational classicalTotal) : Repeated := by
  intro N
  by_contra! h
  have v (n : ℕ) : ∃ c : Point, c.tracks (max n N) :=
    failure_point (h _ (le_max_right _ _))
  choose f r using v
  have y : Tracked f (max N 1000000000000) := by
    refine ⟨by omega,fun n a => ?_⟩
    simpa only [max_eq_left (by omega : N ≤ n)] using r n
  exact y.excludes g

end Projective251
#print axioms Projective251.unedited_near
#print axioms Projective251.Tracked.limit
#print axioms Projective251.Tracked.excludes
#print axioms Projective251.positive_exit
