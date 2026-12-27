import PulseGaps

/-!
A positive integer shift and a nonempty set of omitted ranks form
one counted pair. The support, budget and menu can all vary.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Zero251 Filter

structure Rule where
  length : ℕ → ℕ
  budget : ℕ → ℕ
  menu : ℕ → Finset ℕ

def valid (B : Rule) (r w u : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Ico r (r+min w (B.length r)) ∧ 0 < A.card ∧ A.card ≤ B.budget r ∧
  0 < u ∧ u ∈ B.menu r

def entries (B : Rule) (r w : ℕ) : Finset (Finset ℕ × ℕ) := by
  classical
  exact (((Ico r (r+min w (B.length r))).powerset ×ˢ B.menu r)).filter
    fun x => 0 < x.1.card ∧ x.1.card ≤ B.budget r ∧ 0 < x.2 ∧ Accept r w x.2 x.1

def Live (B : Rule) (W : ℕ → ℕ) (r : ℕ) : Prop :=
  0 < (entries B r (W r)).card

variable {B : Rule} {r w u : ℕ} {A : Finset ℕ} {W : ℕ → ℕ}

theorem mem_entries :
    (A,u) ∈ entries B r w ↔ valid B r w u A ∧ Accept r w u A := by
  simp only [entries,valid,mem_filter,mem_product,mem_powerset]
  tauto

theorem live_iff : Live B W r ↔
    ∃ A : Finset ℕ, ∃ u : ℕ, valid B r (W r) u A ∧ Accept r (W r) u A := by
  rw [Live,card_pos]
  constructor
  · rintro ⟨⟨A,u⟩,g⟩
    exact ⟨A,u,mem_entries.mp g⟩
  · rintro ⟨A,u,h⟩
    exact ⟨(A,u),mem_entries.mpr h⟩

theorem valid.bound (h : valid B r w u A) : A ⊆ range (r+w) ∧ A.card ≤ w := by
  constructor
  · intro i s
    have g := (mem_Ico.mp (h.1 s)).2
    exact mem_range.mpr (by omega)
  · have b := card_le_card h.1
    rw [Nat.card_Ico] at b
    omega

theorem live_pulse (h : Live B W r) : AnyPulse W r := by
  obtain ⟨A,u,a,g⟩ := live_iff.mp h
  exact ⟨A.card,a.2.1,a.bound.2,accepted_pulse a.bound.1 g⟩

theorem empty_of_irrational (g : Regular W) (irr : type_of% @Erdos251.erdos_251) :
    Bands W (Live B W) :=
  ((pulse_iff g).mp irr).weaken (Eventually.of_forall fun _ => live_pulse)

theorem census_iff (g : Regular W) (d : Supply W (Live B W)) :
    (type_of% @Erdos251.erdos_251) ↔ Bands W (Live B W) :=
  g.pinned (Eventually.of_forall fun _ => live_pulse) d

end LocalShift251
#print axioms LocalShift251.mem_entries
#print axioms LocalShift251.valid.bound
#print axioms LocalShift251.live_pulse
#print axioms LocalShift251.empty_of_irrational
#print axioms LocalShift251.census_iff
