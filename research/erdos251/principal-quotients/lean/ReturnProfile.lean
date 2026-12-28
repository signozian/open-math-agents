import RigidPacking

/-!
A prescribed number of initial returns at the minimal spacing
identifies every maximizing length, and the count up to the first
break is obtained by integer division.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def Profile (x r : ℝ) (q A : ℕ) : Prop :=
  (∀ M : ℕ, countZero x r M*q ≤ M) ∧
  (∀ M : ℕ, M/q ≤ A → countZero x r M=M/q) ∧
  ∀ M : ℕ, 0 < M → (countZero x r M*q=M ↔ ∃ k ∈ Icc 1 A, M=k*q)

variable {x r : ℝ} {q A : ℕ}

theorem Isolated.profile (h : Isolated x r q) (p : 0 < q) (l : 0 ≤ r)
    (v : ∀ k ∈ Icc 1 A, inside (((k*q:ℕ):ℝ)*x) r)
    (w : ¬inside ((((A+1)*q:ℕ):ℝ)*x) r) : Profile x r q A := by
  let s := fun M : ℕ => (Icc 1 M).filter (fun i : ℕ => inside (i*x) r)
  have a (M : ℕ) (i : ℕ) (hi : i ∈ s M) : q ≤ i ∧ i ≤ M := by
    obtain ⟨e,z,k⟩ := mem_filter.mp hi
    obtain ⟨b,c⟩ := mem_Icc.mp e
    exact ⟨le_of_not_gt (fun t => h i b t ⟨z,by linarith only [l,k]⟩),c⟩
  have d (M : ℕ) (i : ℕ) (hi : i ∈ s M) (j : ℕ) (hj : j ∈ s M) (t : i < j) :
      q ≤ j-i := h.gaps i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 t
  have b (M : ℕ) := Average251.packed (s M) (a M) (d M)
  have exact_count (M : ℕ) (k : M/q ≤ A) : (s M).card=M/q := by
    apply le_antisymm ((Nat.le_div_iff_mul_le p).mpr (b M))
    have t : (Icc 1 (M/q)).image (fun i => i*q) ⊆ s M := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      obtain ⟨e,u⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos e p,(Nat.le_div_iff_mul_le p).mp u⟩,
        v i (mem_Icc.mpr ⟨e,u.trans k⟩)⟩
    have f := card_le_card t
    rw [card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_right p e),Nat.card_Icc] at f
    omega
  refine ⟨b,exact_count,?_⟩
  intro M g
  change (s M).card*q=M ↔ _
  constructor
  · intro e
    have r : (s M).card ≤ A := by
      by_contra! k
      have t := packed_equality (s M) (a M) (d M) e (A+1) (by omega) k
      exact w (mem_filter.mp t).2
    have z : (s M).card ≠ 0 := by intro m;rw [m,zero_mul] at e;omega
    exact ⟨_,mem_Icc.mpr ⟨Nat.pos_of_ne_zero z,r⟩,e.symm⟩
  rintro ⟨k,t,e⟩
  subst M
  have u := (mem_Icc.mp t).2
  rw [exact_count _ (by rw [Nat.mul_div_cancel _ p];exact u),Nat.mul_div_cancel _ p]

end Principal251
#print axioms Principal251.Isolated.profile
