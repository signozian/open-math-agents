import ActualFiber

/-!
A bound for an arbitrary finite collection of exact outcomes and
the resulting lower bound for the number of different numerators.
-/
noncomputable section
namespace Erase251
open Remote251 Finset

def masks (N m : ℕ) := powersetCard m (range N)

def level (N m W : ℕ) := (masks N m).filter (fun A => closed A N = W)

theorem masks_size (N m : ℕ) : (masks N m).card = N.choose m := by
  simp [masks,card_powersetCard]

theorem at_level (N m W b L : ℕ) (B : ℝ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B (T N) ≤ (m:ℝ)*L) :
    (level N m W).card ≤ (4*L)^m := by
  apply closed_bound _ W N m b _ B hl hb cost
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).1
  · exact fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  · exact fun _ h => (mem_filter.mp h).2

theorem target_count (F : Finset (Finset ℕ)) (Z : Finset ℕ) (N m b L : ℕ)
    (B : ℝ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B (T N) ≤ (m:ℝ)*L)
    (loc : ∀ A ∈ F, A ⊆ range N) (count : ∀ A ∈ F, A.card = m)
    (inside : ∀ A ∈ F, closed A N ∈ Z) : F.card ≤ Z.card * (4*L)^m := by
  have map : (F : Set (Finset ℕ)).MapsTo (fun A => closed A N) Z := inside
  rw [card_eq_sum_card_fiberwise map]
  have one (W : ℕ) (_ : W ∈ Z) :
      (F.filter (fun A => closed A N = W)).card ≤ (4*L)^m := by
    apply closed_bound _ W N m b _ B hl hb cost
    · exact fun _ h => loc _ (mem_filter.mp h).1
    · exact fun _ h => count _ (mem_filter.mp h).1
    · exact fun _ h => (mem_filter.mp h).2
  simpa only [sum_const,smul_eq_mul] using sum_le_sum one

theorem outputs (N m b L : ℕ) (B : ℝ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B (T N) ≤ (m:ℝ)*L) :
    N.choose m ≤ ((masks N m).image (fun A => closed A N)).card * (4*L)^m := by
  rw [← masks_size]
  apply target_count _ _ N m b _ B hl hb cost
  · exact fun _ h => (mem_powersetCard.mp h).1
  · exact fun _ h => (mem_powersetCard.mp h).2
  · exact fun _ h => mem_image_of_mem _ h

end Erase251
#print axioms Erase251.target_count
#print axioms Erase251.outputs
