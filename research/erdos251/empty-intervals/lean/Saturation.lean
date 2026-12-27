import JumpLaw

/-!
A finite observable with two possible asymptotic behaviors. It
eventually recovers a fixed denominator minus one, or attains its
exponential cap throughout arbitrarily late eightfold intervals.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def Rising : Prop := ∀ w : ℕ, ∃ N : ℕ, ∀ t ≥ N, w ≤ recordGap t
def FullBands : Prop := ∀ N : ℕ, ∃ J ≥ N, ∀ t ≥ J, t ≤ 8*J → recordGap t = cutoff t

variable {t w d : ℕ}

theorem late_cutoff (h : w ≤ t) : w ≤ cutoff t := by
  rcases eq_or_lt_of_le (Nat.zero_le w) with e|p
  · rw [← e]; exact Nat.zero_le _
  exact (Nat.lt_two_pow_self (n:=w)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem pinned_record_iff : (type_of% @Erdos251.erdos_251) ↔ Rising := by
  rw [pinned_pair_iff]
  constructor
  · intro f w
    obtain ⟨N,g⟩ := f w
    exact ⟨N+w,fun t b => record_lower (late_cutoff (by omega)) (g t (by omega))⟩
  intro f w
  obtain ⟨N,g⟩ := f w
  exact ⟨N+w,fun t b => (record_iff (late_cutoff (by omega))).mp (g t (by omega))⟩

theorem rising_full (f : Rising) : FullBands := by
  intro N
  by_contra! no
  obtain ⟨a,l,_,v⟩ := no (N+256) (by omega)
  have z := (record_bound a).lt_of_ne v
  have fixed : ∀ t ≥ a, recordGap t = recordGap a := by
    intro t h
    induction t,h using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have b : recordGap t < cutoff t := by rw [ih];exact z.trans_le (cutoff_mono ht)
      have m := record_mono (by omega : 64 ≤ t) (Nat.le_succ t)
      rcases eq_or_lt_of_le m with e|r
      · exact e.symm.trans ih
      obtain ⟨u,w,x,y⟩ := no (t+3) (by omega)
      exact False.elim (y (jump_law (by omega) b r w x))
  obtain ⟨K,k⟩ := f (recordGap a+1)
  have p := k (K+a) (by omega)
  rw [fixed (K+a) (by omega)] at p
  omega

theorem full_rising (f : FullBands) : Rising := by
  intro w
  obtain ⟨J,p,a⟩ := f (w+64)
  refine ⟨J,fun t b => ?_⟩
  have l : w ≤ recordGap J := by rw [a J le_rfl (by omega)];exact late_cutoff (by omega)
  exact l.trans (record_mono (by omega) b)

theorem pinned_full_iff : (type_of% @Erdos251.erdos_251) ↔ FullBands :=
  pinned_record_iff.trans ⟨rising_full,full_rising⟩

theorem exact_limit (g : Denominator d) : ∃ N : ℕ, ∀ t ≥ N, recordGap t+1=d :=
  ⟨d+64,fun _ b => record_exact (by omega) g (late_cutoff (by omega))⟩

theorem dichotomy : FullBands ∨ ∃ d, Denominator d ∧
    ∃ N : ℕ, ∀ t ≥ N, recordGap t+1=d := by
  by_cases h : Irrational classicalTotal
  · exact Or.inl (pinned_full_iff.mp (pinned_origin.mpr h))
  obtain ⟨d,g⟩ := denominator_of_rational h
  exact Or.inr ⟨d,g,exact_limit g⟩

end Interval251
#print axioms Interval251.late_cutoff
#print axioms Interval251.pinned_record_iff
#print axioms Interval251.rising_full
#print axioms Interval251.full_rising
#print axioms Interval251.pinned_full_iff
#print axioms Interval251.exact_limit
#print axioms Interval251.dichotomy
