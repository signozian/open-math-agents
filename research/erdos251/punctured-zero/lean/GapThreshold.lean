import CompositeReturn
import CommonRun
import SieveCoordinate
import OutsideCount

/-!
On the actual preceding gap, the finite integer test has at most one
solution at any late enough rank. It has one exactly at the predicted
length decreases, provided the real replacement is inside the gap.
-/
noncomputable section
namespace Info251
open Remote251 Zero251 Filter

def Literal (i h d z : ℕ) : Prop :=
  p (i-1) < z ∧ z < p i ∧ ¬z.Prime ∧ Pass i h d z

theorem literal_exact {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ h ≤ i, ∀ z : ℕ,
      Literal i h d z ↔ p (i-1) < z ∧ z < p i ∧ Grid d ∧ (z:ℝ) = collapse i h := by
  filter_upwards [exact_collapse hd] with i test h hi z
  have gate (r : z < p i) : Pass i h d z ↔ Grid d ∧ (z:ℝ) = collapse i h := by
    have b : (z:ℝ) ≤ 3*cap (3*i) := by
      have s₀ : (z:ℝ) < p i := by exact_mod_cast r
      have s₁ : (p i:ℝ) ≤ T i := sub_nonneg.mp (G_nonneg i)
      refine s₀.le.trans (s₁.trans ((tail_height i).2.trans ?_))
      unfold cap
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    simpa only [Int.cast_natCast] using
      test h hi (z:ℤ) (by simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) z)] using b)
  constructor
  · rintro ⟨l,r,_,pass⟩
    exact ⟨l,r,(gate r).mp pass⟩
  · rintro ⟨l,r,ok⟩
    exact ⟨l,r,between_not_prime l r,(gate r).mpr ok⟩

theorem literal_threshold {d D j : ℕ} (hd : 0 < d)
    (red : Reduced D (T j)) (odd : Nat.Coprime 2 D) :
    ∀ᶠ i in atTop, ∀ h ≤ i, 0 < h → GapAt i h →
      ((∃! z : ℕ, Literal i h d z) ↔ Grid d ∧ (D:ℤ) ∣ 2^h-1) := by
  filter_upwards [literal_exact hd,eventually_ge_atTop j] with i test le h hi hp g
  constructor
  · rintro ⟨z,w,_⟩
    obtain ⟨_,_,grid,e⟩ := (test h hi z).mp w
    exact ⟨grid,(integer_extension red odd le).mp
      ⟨z,(joined_iff ..).mpr (by simpa only [Int.cast_natCast] using e)⟩⟩
  · rintro ⟨grid,x⟩
    obtain ⟨z,l,r,t⟩ := (gap_extension red odd le g.1 hp g.2).mpr x
    have e : (z.toNat:ℝ) = collapse i h := by
      rw [← (joined_iff ..).mp t]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ z))
    refine ⟨z.toNat,(test h hi _).mpr ⟨by omega,by omega,grid,e⟩,?_⟩
    intro y wy
    have ey := ((test h hi y).mp wy).2.2.2
    exact_mod_cast ey.trans e.symm

end Info251
#print axioms Info251.literal_exact
#print axioms Info251.literal_threshold
