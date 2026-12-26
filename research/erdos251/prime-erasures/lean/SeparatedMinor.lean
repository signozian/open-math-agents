import PivotExpansion

/-!
A large family of vectors with separated coordinates yields a large
minor relative to one fixed reference vector. The number of choices
in the union bound is d+1 rows, including that reference.
-/
noncomputable section
namespace Erase251
open Finset

variable {α ι : Type*} {n : ℕ} {δ : ℝ}

theorem repeat_pivots (F : Finset α) (Z : Finset ℝ) (f : α → ι → ℝ)
    (alphabet : ∀ a ∈ F, ∀ i, f a i ∈ Z)
    (h : Z.card ^ n < F.card) (u : Fin n → ι) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ ∀ j, f a (u j) = f b (u j) := by
  classical
  have l : (Fintype.piFinset (fun _ : Fin n => Z)).card < F.card := by
    rwa [Fintype.card_piFinset_const]
  obtain ⟨a,ha,b,hb,ne,e⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to l (f := fun a j => f a (u j))
      (fun a ha => Fintype.mem_piFinset.mpr (fun _ => alphabet a ha _))
  exact ⟨a,ha,b,hb,ne,congrFun e⟩

theorem separated_minor (F : Finset α) (Z : Finset ℝ) (f : α → ι → ℝ)
    (y : ι → ℝ) (pos : 0 < δ) (alphabet : ∀ a ∈ F, ∀ i, f a i ∈ Z)
    (sep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∃ i, δ ≤ |f a i - f b i|)
    (n : ℕ) (plenty : ∀ k < n, Z.card ^ k < F.card) :
    ∃ (x : Fin n → α) (u : Fin n → ι), (∀ i, x i ∈ F) ∧
      (δ/2)^n ≤ |(blockMatrix f y x u).det| := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    rw [pow_zero,Matrix.det_fin_zero,abs_one]
  | succ n ih =>
    obtain ⟨x,u,mem,large⟩ := ih (fun k h => plenty k (by omega))
    obtain ⟨a,ha,b,hb,ne,eq⟩ := repeat_pivots F Z f alphabet (plenty n (by omega)) u
    obtain ⟨v,dif⟩ := sep a ha b hb ne
    let D (w : α) := (blockMatrix f y (Fin.cons w x) (Fin.cons v u)).det
    have sub : D a - D b = (f a v - f b v)*(blockMatrix f y x u).det :=
      append_pivot f y x u a b v eq
    have bound : δ*(δ/2)^n ≤ |D a| + |D b| := by
      have h := abs_sub_le (D a) 0 (D b)
      rw [sub_zero,zero_sub,abs_neg,sub,abs_mul] at h
      exact (mul_le_mul dif large (by positivity) (abs_nonneg _)).trans h
    have choose : ∃ w ∈ F, (δ/2)^(n+1) ≤ |D w| := by
      rw [pow_succ]
      by_cases c : (δ/2)^n*(δ/2) ≤ |D a|
      · exact ⟨a,ha,c⟩
      · exact ⟨b,hb,by linarith⟩
    obtain ⟨w,hw,big⟩ := choose
    refine ⟨Fin.cons w x,Fin.cons v u,?_,big⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hw
    | succ j => simpa only [Fin.cons_succ] using mem j

end Erase251
#print axioms Erase251.repeat_pivots
#print axioms Erase251.separated_minor
