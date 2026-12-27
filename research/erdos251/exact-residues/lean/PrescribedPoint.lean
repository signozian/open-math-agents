import MasterPhase

/-!
A lower bound at the unedited residue, and the exact interpretation
of this class when the multiplier clears the original denominator.
-/
noncomputable section
namespace Peak251
open Finset Erase251 Remote251 Zero251 Info251
open Classical

def reference (n e l : ℕ) :=
  (powersetCard e (range n)).filter fun A => closed A n ≡ pre n [MOD 2^l]

def fixedZero (n e d v : ℕ) :=
  (powersetCard e (range n)).filter fun A => ∃ z : ℤ, (d:ℝ)*2^v*front A n = z

theorem reference_lower (b e l : ℕ) :
    b.choose e ≤ (reference (b+l) e l).card := by
  have incl : powersetCard e (range b) ⊆ reference (b+l) e l := by
    intro A h
    obtain ⟨a,n⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a.trans (range_mono (by omega)),n⟩,
      early_phase a l⟩
  simpa only [card_powersetCard,card_range] using card_le_card incl

theorem at_zero {n e d v l : ℕ} (len : n = e+v+l) (od : Odd d) (grid : Grid d) :
    fixedZero n e d v = reference n e l := by
  ext A
  simp only [fixedZero,reference,mem_filter]
  apply and_congr_right
  intro h
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact phase_zero (by rw [kept_eq _ _ s,c]; omega) od grid

theorem forced_atom {n e d v l : ℕ} (len : n = e+v+l) (od : Odd d) (grid : Grid d) :
    (e+v).choose e ≤ (fixedZero n e d v).card := by
  rw [at_zero len od grid,len]
  exact reference_lower _ _ _

end Peak251
#print axioms Peak251.reference_lower
#print axioms Peak251.at_zero
#print axioms Peak251.forced_atom
