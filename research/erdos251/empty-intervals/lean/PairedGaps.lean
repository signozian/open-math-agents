import RationalScales

/-!
A pair of consecutive finite tests removes the exceptional set.
The longest common gap in either range eventually detects every
fixed width in the irrational case, or the exact denominator
minus one in the rational case.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

open Filter

def PairGap (t w : ℕ) : Prop := Gap t w ∨ Gap (t+1) w

variable {t w d : ℕ}

theorem rational_pair (h : 64 ≤ t) (g : Denominator d) (r : d ≤ 2^(189*t))
    (c : 2*w ≤ 2^(55*t)) : PairGap t w ↔ w < d := by
  refine ⟨?_,fun s => Or.inl ((rational_gap h g r c).mpr s)⟩
  exact fun a => a.elim (gap_upper h g.1 g.2.1) (gap_upper (by omega) g.1 g.2.1)

theorem ordinary_widths (x : Irrational classicalTotal) (w : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ¬exceptional t → Gap t w := by
  obtain ⟨N,e⟩ := eventually_atTop.mp (bounded_gone (Nat.factorial_pos w) x 0)
  refine ⟨N+2*w+64,?_⟩
  intro t h g
  apply gap_lower (by omega) g
  · exact (Nat.lt_two_pow_self (n:=2*w)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! b
  exact e (251*t) (by omega) ∅ (empty_subset _) (by simp)
    (Nat.dvd_factorial (first_pos _ _) b)

theorem unbounded_pair (x : Irrational classicalTotal) (w : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, PairGap t w := by
  obtain ⟨N,v⟩ := ordinary_widths x w
  refine ⟨max N 64,?_⟩
  intro t h
  exact (adjacent (by omega : 64 ≤ t)).imp (v t (by omega)) (v (t+1) (by omega))

theorem pinned_pair_iff : (type_of% @Erdos251.erdos_251) ↔
    ∀ w : ℕ, ∃ N : ℕ, ∀ t ≥ N, PairGap t w := by
  rw [pinned_origin]
  refine ⟨unbounded_pair,?_⟩
  intro h
  by_contra rat
  obtain ⟨d,g⟩ := denominator_of_rational rat
  obtain ⟨N,y⟩ := h d
  obtain a|a := y (N+64) (by omega)
  · exact (gap_upper (by omega) g.1 g.2.1 a).false
  · exact (gap_upper (by omega) g.1 g.2.1 a).false

theorem gap_meets (a : BandGap t) : Gap t (2^(55*t)) := by
  obtain ⟨x,⟨l,u⟩,v⟩ := a
  exact ⟨x,l,u,v⟩

theorem pinned_bandgap_iff : (type_of% @Erdos251.erdos_251) ↔
    ∀ N : ℕ, ∃ J ≥ N, ∀ t ≥ J, 3*t ≤ 4*J → BandGap t := by
  rw [pinned_origin]
  constructor
  · intro h N
    obtain ⟨J,b,g⟩ := good_run h (max N 64)
    exact ⟨J,by omega,fun t l v => good_block (by omega) (g t l v)⟩
  intro h
  by_contra rat
  obtain ⟨d,g⟩ := denominator_of_rational rat
  obtain ⟨J,z,v⟩ := h (d+64)
  have a := gap_upper (by omega : 64 ≤ J) g.1 g.2.1 (gap_meets (v J le_rfl (by omega)))
  exact a.not_ge ((Nat.lt_two_pow_self (n:=d)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

set_option exponentiation.threshold 12000 in
theorem paired_closed (h : 42000000000000000 ≤ 251*t) : PairGap t (2^1120) :=
  (adjacent (by omega : 64 ≤ t)).imp (closed_gap (by omega) h)
    (closed_gap (by omega) (by omega))

set_option exponentiation.threshold 12000 in
theorem paired_measured (e : Measured) (h : 2^32 ≤ 251*t) : PairGap t (2^7296) :=
  (adjacent (by omega : 64 ≤ t)).imp (measured_gap e (by omega) h)
    (measured_gap e (by omega) (by omega))

end Interval251
#print axioms Interval251.rational_pair
#print axioms Interval251.ordinary_widths
#print axioms Interval251.unbounded_pair
#print axioms Interval251.pinned_pair_iff
#print axioms Interval251.pinned_bandgap_iff
#print axioms Interval251.paired_closed
#print axioms Interval251.paired_measured
