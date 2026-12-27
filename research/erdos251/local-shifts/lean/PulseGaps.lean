import AbsentPulses
import PulsePeriod

/-!
Test for the exact pinned problem, independent of a choice of odd
denominator. A regular width need not be a fixed fraction of the rank.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Filter

variable {W : ℕ → ℕ} {P Q : ℕ → Prop}

theorem Bands.weaken (g : Bands W P) (h : ∀ᶠ r in atTop, Q r → P r) : Bands W Q := by
  obtain ⟨k,b⟩ := eventually_atTop.1 h
  intro N
  obtain ⟨a,l,off⟩ := g (N+k)
  exact ⟨a,by omega,fun r x y t => off r x y (b r (by omega) t)⟩

theorem Bands.denies (g : Bands W P) :
    ¬ (∀ᶠ a in atTop, ∃ r : ℕ, a < r ∧ r ≤ a+W a ∧ P r) := by
  intro dense
  obtain ⟨k,b⟩ := eventually_atTop.1 dense
  obtain ⟨a,l,off⟩ := g k
  obtain ⟨r,x,y,t⟩ := b a l
  exact off r x y t

def Supply (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ q : ℚ, classicalTotal = (q:ℝ) →
     ∀ᶠ a in atTop, ∃ r : ℕ, a < r ∧ r ≤ a+W a ∧ P r

theorem Regular.supply (g : Regular W) : Supply W (AnyPulse W) := by
  intro q eq
  obtain ⟨e,p,hit⟩ := g.recurrence eq
  obtain ⟨N,h⟩ := eventually_atTop.1 hit
  filter_upwards [eventually_ge_atTop N,g.grows.eventually (eventually_gt_atTop 0)]
    with a l w
  exact ⟨a+1,by omega,by omega,e,p,h _ (by omega)⟩

theorem Regular.pinned (g : Regular W)
    (test : ∀ᶠ r in atTop, P r → AnyPulse W r) (realize : Supply W P) :
    (type_of% @Erdos251.erdos_251) ↔ Bands W P := by
  change Irrational total ↔ _
  constructor
  · exact fun h => (g.absent (sufficient (pinned_iff.mp h))).weaken test
  · intro empty
    have ir : Irrational classicalTotal := by
      by_contra rat
      obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
      exact empty.denies (realize q eq)
    rw [classicalTotal_eq] at ir
    exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast ir)

theorem pulse_iff (g : Regular W) :
    (type_of% @Erdos251.erdos_251) ↔ Bands W (AnyPulse W) :=
  g.pinned (Eventually.of_forall fun _ t => t) g.supply

theorem dyadic_pulse_iff :
    (type_of% @Erdos251.erdos_251) ↔ Bands id (AnyPulse id) :=
  pulse_iff linear_regular

end LocalShift251
#print axioms LocalShift251.Bands.denies
#print axioms LocalShift251.Regular.supply
#print axioms LocalShift251.Regular.pinned
#print axioms LocalShift251.pulse_iff
#print axioms LocalShift251.dyadic_pulse_iff
