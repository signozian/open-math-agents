import PuncturedWord

/-!
A bound for the number of possible missing labels in a fixed interval.
The integer lattice index and each of its fibers are counted separately.
-/
namespace Info251
open Finset

theorem width_count {S : Finset ℤ} {c : ℤ} {n : ℕ} (pos : 0 ≤ c)
    (w : ∀ x ∈ S, ∀ y ∈ S, c*(x-y) < c*(n:ℤ)) : S.card ≤ n := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    have ha : a ∈ S := min'_mem S h
    have incl : S ⊆ Icc a (a+n-1) := by
      intro x hx
      have b := lt_of_mul_lt_mul_left (w x hx a ha) pos
      exact mem_Icc.mpr ⟨min'_le S x hx,by omega⟩
    have c0 := card_le_card incl
    rw [Int.card_Icc] at c0
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem modular_fiber {S : Finset ℤ} {c q B b H : ℤ} {r t : ℕ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (width : ∀ x ∈ S, ∀ y ∈ S, x-y ≤ H)
    (test : ∀ x ∈ S, ∃ z : ℤ, |c*x + b - q*z| ≤ B)
    (range_bound : c*H+2*B < q*(r:ℤ)) (fiber_bound : 2*B < c*(t:ℤ)) :
    S.card ≤ t*r := by
  choose! f hf using test
  have a : (S.image f).card ≤ r := by
    apply width_count hq
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have m := mul_le_mul_of_nonneg_left (width x hx y hy) hc
    linarith only [range_bound,m,(abs_le.mp (hf x hx)).1,(abs_le.mp (hf y hy)).2]
  refine le_trans (card_le_mul_card_image_of_maps_to
    (fun x hx => mem_image_of_mem f hx) t ?_) (Nat.mul_le_mul_left t a)
  intro z _
  apply width_count hc
  intro x hx y hy
  obtain ⟨hx,hxz⟩ := mem_filter.mp hx
  obtain ⟨hy,hyz⟩ := mem_filter.mp hy
  have l := (abs_le.mp (hf x hx)).2
  have k := (abs_le.mp (hf y hy)).1
  rw [hxz] at l
  rw [hyz] at k
  linarith only [l,k,fiber_bound]

end Info251
#print axioms Info251.width_count
#print axioms Info251.modular_fiber
