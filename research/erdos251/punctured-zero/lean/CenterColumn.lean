import GateAlgebra

/-!
The undisclosed symbol at rank i has coefficient exactly 2^j when
j symbols follow it, even when the other symbols are signed.
-/
namespace Info251
open Finset

def fill (x : ℕ → ℤ) (i : ℕ) (u : ℤ) (k : ℕ) : ℤ :=
  if k = i then u else x k

theorem center_weight (x : ℕ → ℤ) (i j : ℕ) (u : ℤ) :
    horner (fill x i u) (i+1+j) =
      2^j*u + horner (fill x i 0) (i+1+j) := by
  have h : horner (fill x i u) i = horner (fill x i 0) i := by
    apply agree_prefix
    intro k hk
    simp [fill,hk.ne]
  have g : horner (fun k => fill x i u (i+1+k)) j =
      horner (fun k => fill x i 0 (i+1+k)) j := by
    apply agree_prefix
    intro k _
    simp [fill,show i+1+k ≠ i by omega]
  rw [horner_join (fill x i u) (i+1),horner_join (fill x i 0) (i+1),g]
  simp only [horner,h,fill,if_true]
  ring

theorem count_center {S : Finset ℤ} (x : ℕ → ℤ) (i j d H r t : ℕ) (W : ℤ)
    (span : ∀ u ∈ S, ∀ v ∈ S, u-v ≤ W)
    (hit : ∀ u ∈ S, Gate (fill x i u) (i+1+j) d H)
    (range_bound : (d:ℤ)*2^j*W+2*(d*H) < 2^(i+1+j)*(r:ℤ))
    (fiber_bound : 2*((d:ℤ)*H) < d*2^j*(t:ℤ)) :
    S.card ≤ t*r := by
  apply modular_fiber (b:=(d:ℤ)*horner (fill x i 0) (i+1+j))
    (by positivity) (by positivity) span _ range_bound fiber_bound
  intro u hu
  obtain ⟨q,b⟩ := hit u hu
  refine ⟨q,?_⟩
  rw [center_weight,mul_add,← mul_assoc] at b
  exact b

theorem column_product {k C : ℕ} {S : Finset (Fin k → ℤ)}
    (bound : ∀ i : Fin k, (S.image (fun f => f i)).card ≤ C) : S.card ≤ C^k := by
  let A (i : Fin k) := S.image (fun f => f i)
  have incl : S ⊆ Fintype.piFinset A := by
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun g => g i) hf
  refine (card_le_card incl).trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin k, C := prod_le_prod' (fun i _ => bound i)
    _ = C^k := by simp

end Info251
#print axioms Info251.center_weight
#print axioms Info251.count_center
#print axioms Info251.column_product
