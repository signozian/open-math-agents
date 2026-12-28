import GapRecord

/-!
Falling short of the cap produces one rational witness with a
small denominator. The denominator is bounded using the earlier
record length, even if the witness occurs at the second scale.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {t u w : ℕ} {y : ℝ}

theorem gap_less (h : w ≤ u) (v : Gap t u) : Gap t w := by
  obtain ⟨x,l,r,f⟩ := v
  refine ⟨x,l,by omega,?_⟩
  intro m z
  obtain ⟨i,j⟩ := mem_Ico.mp z
  exact f m (mem_Ico.mpr ⟨i,by omega⟩)

theorem record_iff (h : w ≤ cutoff t) : w ≤ recordGap t ↔ PairGap t w :=
  ⟨fun p => (record_spec t).imp (gap_less p) (gap_less p),record_lower h⟩

theorem from_later (h : 64 ≤ t) (l : t < u)
    (a : |scaleError (251*u) y| ≤ 3*T (2*(251*u))) :
    32*|scaleError (251*t) y| ≤ T (2*(251*t)) := by
  induction u,l using Nat.le_induction with
  | base => exact transfer_near h (by omega) (by omega) a
  | succ u hu ih =>
    have b := transfer_near (by omega : 64 ≤ u) (by omega) (by omega) a
    apply ih
    linarith only [b,tail_two (2*(251*u))]

theorem small_absolute (h : 64 ≤ t)
    (a : |scaleError (251*t) y| ≤ 3*T (2*(251*t))) :
    (2:ℝ)^(501*t)*|classicalTotal-y| ≤ 1 := by
  have c : (16:ℝ)*cap (251*t) ≤ 2^t := by exact_mod_cast growth h
  rw [scaleError,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(2*(251*t))),
    show 2*(251*t)=t+501*t by omega,pow_add] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^t)
  have v : T (2*(251*t)) ≤ (cap (251*t):ℝ) := cap_upper _
  rw [show 2*(251*t)=t+501*t by omega] at v
  linarith only [c,a,v,show (0:ℝ) < 2^t by positivity]

structure Witness (t b : ℕ) (y : ℝ) : Prop where
  pos : 0 < b
  price : b ≤ recordGap t+1
  low : b ≤ cutoff t
  grid : clears b y
  near : ∃ u : ℕ, t ≤ u ∧ u ≤ t+1 ∧ |scaleError (251*u) y| ≤ 3*T (2*(251*u))

theorem witness_exists (h : 64 ≤ t) (p : recordGap t < cutoff t) :
    ∃ b y, Witness t b y := by
  have no : ¬PairGap t (recordGap t+1) :=
    fun a => (Nat.lt_succ_self _).not_ge (record_lower p a)
  have c : 2*(recordGap t+1) ≤ 2^(55*t) :=
    (Nat.mul_le_mul_left 2 (show recordGap t+1 ≤ cutoff t from p)).trans
      (cutoff_twice (by omega : 0 < t)).le
  rcases adjacent h with e|e
  · obtain ⟨v,u⟩ := no_gap_witness h e c (fun a => no (Or.inl a))
    exact ⟨_,_,first_pos _ _,v,v.trans p,aim_cleared _ _,t,le_rfl,by omega,u⟩
  have k := c.trans (Nat.pow_le_pow_right (by decide) (by omega : 55*t ≤ 55*(t+1)))
  obtain ⟨v,u⟩ := no_gap_witness (by omega) e k (fun a => no (Or.inr a))
  exact ⟨_,_,first_pos _ _,v,v.trans p,aim_cleared _ _,t+1,by omega,le_rfl,u⟩

end Interval251
#print axioms Interval251.gap_less
#print axioms Interval251.record_iff
#print axioms Interval251.from_later
#print axioms Interval251.small_absolute
#print axioms Interval251.witness_exists
