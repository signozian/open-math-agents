import GapPersistence

/-!
A finite, nondecreasing observable. At scale t it is the longer
of the two largest simultaneous gaps, capped at 2^(55t-1). There
is no running maximum over the preceding scales.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def cutoff (t : ℕ) := 2^(55*t-1)
def recordGap (t : ℕ) := Nat.findGreatest (PairGap t) (cutoff t)

variable {t u w d : ℕ}

theorem cutoff_mono : Monotone cutoff :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_twice (h : 0 < t) : 2*cutoff t = 2^(55*t) := by
  rw [cutoff,← pow_succ',show 55*t-1+1=55*t by omega]

theorem cutoff_below (t : ℕ) : cutoff t ≤ 2^(55*t) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem record_bound (t : ℕ) : recordGap t ≤ cutoff t := Nat.findGreatest_le _

theorem record_spec (t : ℕ) : PairGap t (recordGap t) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  refine Or.inl ⟨start t,le_rfl,by simpa only [Nat.add_zero] using ordered t,?_⟩
  intro m hm
  obtain ⟨l,r⟩ := mem_Ico.mp hm
  omega

theorem record_lower (a : w ≤ cutoff t) (p : PairGap t w) :
    w ≤ recordGap t := Nat.le_findGreatest a p

theorem record_mono (h : 64 ≤ t) (l : t ≤ u) : recordGap t ≤ recordGap u :=
  record_lower ((record_bound t).trans (cutoff_mono l))
    (pair_later h l ((record_bound t).trans (cutoff_below t)) (record_spec t))

theorem record_denominator (h : 64 ≤ t) (g : Denominator d) : recordGap t < d :=
  (record_spec t).elim (gap_upper h g.1 g.2.1) (gap_upper (by omega) g.1 g.2.1)

theorem record_exact (h : 64 ≤ t) (g : Denominator d) (a : d ≤ cutoff t) :
    recordGap t + 1 = d := by
  have p := g.1
  have b := record_denominator h g
  have w : d-1 ≤ cutoff t := by omega
  have l := record_lower w ((rational_pair h g
    (a.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    ((Nat.mul_le_mul_left _ w).trans (cutoff_twice (by omega : 0 < t)).le)).mpr (by omega))
  omega

end Interval251
#print axioms Interval251.cutoff_mono
#print axioms Interval251.cutoff_twice
#print axioms Interval251.record_bound
#print axioms Interval251.record_spec
#print axioms Interval251.record_lower
#print axioms Interval251.record_mono
#print axioms Interval251.record_denominator
#print axioms Interval251.record_exact
