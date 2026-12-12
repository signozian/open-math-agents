import FiveCounts
import WordPivot

/-!
For the first large group, start at its last b primes. Another large
group supplies at least t+1 primes before the common pivot. Other
groups between them may contain any number of primes.
-/
noncomputable section
namespace Window251
open Finset Remote251

structure Layout (y B : ℕ → ℕ) (u r h H : ℕ) : Prop where
  room : ∀ i < 4, r+2 ≤ B i
  range : h < 2^r
  positive : ∀ i < 4, centre (B i) r h ≤ H
  top : ∀ j < 5, ∀ k < y j, p (u+before y j+k) ≤ H
  block : ∀ i < 4, ∀ k < y i,
    p (u+before y i+k) ≡ H-centre (B i) r h [MOD 2^(B i)]
  nested : ∀ i < 4, ∀ j < 5, i < j → ∀ k < y j,
    H ≤ p (u+before y j+k) + unitSize (B i) r

theorem prefix_mono (y : ℕ → ℕ) : Monotone (before y) := by
  intro i j ij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij) (by intros; omega)

theorem layout_pivot {y B : ℕ → ℕ} {u r h H : ℕ} (a : Layout y B u r h H)
    (i j t : ℕ) (hij : i < j) (hj : j < 5)
    (hi : B i ≤ y i) (hlast : t < y j) :
    ∃ n, u ≤ n ∧ n+B i+t < u+before y 5 ∧ Pivot n (B i) r h H t := by
  have i4 : i < 4 := by omega
  let n := u+before y (i+1)-B i
  have close : n+B i = u+before y (i+1) := by
    unfold n
    rw [before_step]
    omega
  have first : before y (i+1) + t < before y 5 := by
    have le : before y (i+1) ≤ before y j := prefix_mono y hij
    have le' : before y (j+1) ≤ before y 5 := prefix_mono y hj
    rw [before_step] at le'
    omega
  refine ⟨n,by unfold n; rw [before_step]; omega,by omega,
    a.room i i4,a.range,a.positive i i4,?_,?_,?_⟩
  · intro l hl
    have e : n+l=u+before y i+(y i-B i+l) := by
      unfold n
      rw [before_step]
      omega
    rw [e]
    exact a.block i i4 _ (by omega)
  · obtain ⟨j',hj',k,hk,eq⟩ := locate y 5 (before y (i+1)) (by omega)
    have ij : i < j' := by
      by_contra! h
      have step : before y (j'+1) ≤ before y (i+1) := prefix_mono y (by omega)
      rw [before_step] at step
      omega
    rw [close,eq,← Nat.add_assoc]
    exact a.nested i i4 j' hj' ij k hk
  · obtain ⟨j',hj',k,hk,eq⟩ := locate y 5 (before y (i+1)+t) first
    rw [close,Nat.add_assoc,eq,← Nat.add_assoc]
    exact a.top j' hj' k hk

theorem weighted_stability {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (z : Ω → ℕ → ℝ)
    (y : Ω → ℕ → ℕ) (B : ℕ → ℕ) (u H : Ω → ℕ) (r h t : ℕ)
    (layout : ∀ x, 0 < w x → Layout (y x) B (u x) r h (H x))
    (large : ∀ x j, j < 5 → 1/25 ≤ z x j → B j ≤ y x j ∧ t < y x j)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (avg : ∀ j < 5, ∑ x, w x * z x j = 1)
    (moment : ∀ j < 5, ∑ x, w x * (z x j)^2 ≤ 447/100) :
    ∃ x, 0 < w x ∧ ∃ i < 4, ∃ n, u x ≤ n ∧ n+B i+t < u x+before (y x) 5 ∧
      Pivot n (B i) r h (H x) t ∧ (∀ l ≤ t, Guard n (B i+l) r h) ∧
      p (n+B i+t) - p (n+B i) ≤ 2^(B i-(r+2)) := by
  obtain ⟨x,hx,i,hi,j,hj,ij,yi,yj⟩ := two_groups w z hw mass avg moment
  obtain ⟨n,above,below,piv⟩ := layout_pivot (layout x hx) i j t ij hj
    (large x i hi yi).1 (large x j hj yj).2
  exact ⟨x,hx,i,by omega,n,above,below,piv,pivot_words piv,pivot_span piv⟩

end Window251
#print axioms Window251.layout_pivot
#print axioms Window251.weighted_stability
