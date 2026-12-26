import UnaryVector
import MessageCost

/-!
A finite bound for every family of omission masks with a common
target value. Even the unedited tail is allowed on the left of
the terminal inequality.
-/
noncomputable section
namespace Erase251
open Finset Remote251

theorem coding_bound {ι : Type*} (F : Finset ι) (m L : ℕ) (hl : 0 < L)
    (f : ι → ℕ → ℕ) (cost : ∀ a ∈ F, ∑ i ∈ range m, f a i ≤ m*L)
    (uniq : ∀ a ∈ F, ∀ b ∈ F, (∀ i < m, f a i = f b i) → a = b) :
    F.card ≤ (4*L)^m := by
  classical
  let target := ((range (2*m)).powerset) ×ˢ (univ : Finset (Fin m → Fin L))
  let send (a : ι) := (markers m L (f a),residue m L hl (f a))
  have small : F.card ≤ target.card := by
    apply card_le_card_of_injOn send
    · intro a ha
      exact mem_product.mpr ⟨mem_powerset.mpr (marker_range hl (cost a ha)),mem_univ _⟩
    · intro a ha b hb eq
      exact uniq _ ha _ hb (unary_unique hl (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  unfold target at small
  rw [card_product,card_powerset,card_range,card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,pow_mul] at small
  rw [mul_pow]
  exact small

theorem family_bound (F : Finset (Finset ℕ)) (x U B : ℝ)
    (N m b L : ℕ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B U ≤ (m:ℝ)*L)
    (count : ∀ A ∈ F, A.card = m) (valid : ∀ A ∈ F, Valid A x N)
    (cap : ∀ A ∈ F, walk A x N ≤ U) : F.card ≤ (4*L)^m := by
  apply coding_bound F m L hl (fun A => message A x B)
  · intro A h
    have t := ((valid A h).message_cost (count A h) hb b (cap A h)).trans cost
    exact_mod_cast t
  · intro A ha C hc
    exact recover (valid A ha) (valid C hc) hb (count A ha) (count C hc)

theorem shared_target (F : Finset (Finset ℕ)) (x U B : ℝ)
    (N m b L : ℕ) (hl : 0 < L) (hb : 0 < B)
    (cost : budget N m b B U ≤ (m:ℝ)*L) (count : ∀ A ∈ F, A.card = m)
    (data : ∀ A ∈ F, A ⊆ range N ∧ T N ≤ walk A x N ∧ walk A x N ≤ U) :
    F.card ≤ (4*L)^m :=
  family_bound F x U B N m b L hl hb cost count
    (fun A h => ⟨(data A h).1,(data A h).2.1⟩) (fun A h => (data A h).2.2)

end Erase251
#print axioms Erase251.coding_bound
#print axioms Erase251.family_bound
#print axioms Erase251.shared_target
