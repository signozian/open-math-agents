import PrescribedPoint

/-!
A direct integer census with two edited words. The hypotheses about
supply and multiplicity are purely finite on each individual scale.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251 Zero251 Filter

def EmptyBands : Prop :=
  ∀ N : ℕ, ∃ a ≥ N, ∀ b : ℕ, a < b → 6*b ≤ a^2 → (hits b).card = 0

theorem no_pairs_iff : EmptyBands ↔ Gaps Witness := by
  simp only [EmptyBands,Gaps,← hits_pos,not_lt,Nat.le_zero]

theorem no_pairs_of_irrational (h : type_of% @Erdos251.erdos_251) :
    EmptyBands := by
  rw [no_pairs_iff]
  intro N
  obtain ⟨a,g,r⟩ := pinned_signal.mp h N
  exact ⟨a,g,fun b t m w => r b t m (witness_signal (by omega) w)⟩

theorem pair_iff (supply : ∀ᶠ e in atTop, Supplies e 1 1) :
    (type_of% @Erdos251.erdos_251) ↔ EmptyBands :=
  (supplied_gap_test supply).trans no_pairs_iff.symm

theorem censored_period {q : ℚ} (eq : classicalTotal = (q:ℝ))
    (supply : ∀ᶠ e in atTop, Supplies e 1 1) :
    ∃ j D : ℕ, q.den = 2^j*D ∧ Nat.Coprime 2 D ∧ 0 < D ∧
      ∀ᶠ e in atTop, 0 < (hits e).card ↔ (D:ℤ) ∣ 2^e-1 := by
  obtain ⟨j,D,f,od,p,h⟩ := signal_period eq
  refine ⟨j,D,f,od,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,population_lower,supply] with e pos a b c
  exact ⟨fun g => a.mp (witness_signal pos (hits_pos.mp g)),
    fun g => b 1 1 c (a.mpr g)⟩

theorem dichotomy :
    ∀ᶠ e in atTop, ∀ l r a b, Supplies e l r → Caps e a b →
      ((hits e).card = 0 ∨ l*r ≤ (hits e).card ∧ (hits e).card ≤ a*b) := by
  filter_upwards [eventually_gt_atTop 0,population_lower,population_upper]
    with e p lo hi l r a b supply caps
  by_cases u : 0 < (hits e).card
  · exact Or.inr ⟨lo l r supply (witness_signal p (hits_pos.mp u)),hi a b caps⟩
  · exact Or.inl (by omega)

end Peak251
#print axioms Peak251.no_pairs_of_irrational
#print axioms Peak251.pair_iff
#print axioms Peak251.censored_period
#print axioms Peak251.dichotomy
