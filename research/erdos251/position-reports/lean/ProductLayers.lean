import Mathlib.Tactic

/-!
Layers of the finite product expansion. A weighted count and a
factorial bound will control the first omitted layer.
-/
noncomputable section
namespace Report251
open Finset
variable {ι R : Type*} [CommSemiring R]

def layer (S : Finset ι) (f : ι → R) (k : ℕ) : R :=
  ∑ B ∈ S.powersetCard k, ∏ i ∈ B, f i

@[simp] theorem layer_zero (S : Finset ι) (f : ι → R) : layer S f 0 = 1 := by
  simp [layer]

@[simp] theorem layer_empty (f : ι → R) (k : ℕ) : layer ∅ f (k+1) = 0 := by
  have h : powersetCard (k+1) (∅ : Finset ι) = ∅ := by
    ext s
    simp [mem_powersetCard]
    rintro rfl
    simp
  simp [layer,h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L1462-L1496 (via LTS Wiki)
-- The real-valued recurrence is used here over any commutative semiring.
theorem layer_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (f : ι → R) (k : ℕ) :
    layer (insert i S) f (k+1) = layer S f (k+1) + f i * layer S f k := by
  have missing (B : Finset ι) (h : B ∈ S.powersetCard k) : i ∉ B :=
    fun hb => hi ((mem_powersetCard.mp h).1 hb)
  have disj : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert i)) := by
    apply disjoint_left.mpr
    intro B hb him
    obtain ⟨A,_,rfl⟩ := mem_image.mp him
    exact hi ((mem_powersetCard.mp hb).1 (mem_insert_self _ _))
  have inj : Set.InjOn (fun B : Finset ι => insert i B) (↑(S.powersetCard k) : Set (Finset ι)) := by
    intro A ha B hb e
    have z := congrArg (fun C : Finset ι => C.erase i) e
    simpa [erase_insert (missing A ha),erase_insert (missing B hb)] using z
  unfold layer
  rw [powersetCard_succ_insert hi,sum_union disj,sum_image inj,mul_sum]
  congr 1
  exact sum_congr rfl (fun B hb => prod_insert (missing B hb))

def startLayers (S : Finset ι) (f : ι → R) (k : ℕ) := ∑ j ∈ range k, layer S f j

theorem start_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (f : ι → R) (k : ℕ) :
    startLayers (insert i S) f (k+1) =
      startLayers S f (k+1) + f i * startLayers S f k := by
  unfold startLayers
  rw [sum_range_succ',sum_range_succ' (fun j => layer S f j)]
  simp_rw [layer_insert hi]
  rw [sum_add_distrib,← mul_sum,layer_zero,layer_zero]
  ac_rfl

end Report251
#print axioms Report251.layer_insert
#print axioms Report251.start_insert
