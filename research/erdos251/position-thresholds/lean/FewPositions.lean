import AlignedScore
import TailSelection

/-!
A trimmed score is a real linear combination of tests reading
at most q positions each. Indices may have an arbitrary layout.
-/
noncomputable section
namespace Bridge251
open Finset
variable {ι : Type*} (R : ι → ℕ → ℕ)

def Covers (q : ℕ) (V : Submodule ℝ (ι → ℝ)) :=
  ∀ B : Finset ℕ, B.card ≤ q → ∀ g : ι → ℝ,
    (∀ x y, (∀ j ∈ B, R x j = R y j) → g x = g y) → g ∈ V

theorem few_positions {V : Submodule ℝ (ι → ℝ)} (q K r : ℕ)
    (A C S : Finset ℕ) (j : ℕ → ℕ)
    (X Y : ι → ℂ) (f : ι → ℕ → ℂ) (a : ℂ)
    (cover : Covers R q V)
    (readX : ∀ x y, (∀ i ∈ A, R x i = R y i) → X x = X y)
    (readY : ∀ x y, (∀ i ∈ C, R x i = R y i) → Y x = Y y)
    (single : ∀ i ∈ S, ∀ x y, R x (j i) = R y (j i) → f x i = f y i)
    (hp : ∀ i ∈ S, 0 < i)
    (left : A.card ≤ q) (right : C.card + r ≤ q) (size : 2*K ≤ r^2) :
    (fun x => score a (X x) (Y x * trim S K (f x))) ∈ V := by
  let t (B : Finset ℕ) (x : ι) := (a * (Y x * ∏ i ∈ B, f x i)).re
  have part (B : Finset ℕ) (hb : B ∈ kept S K) : t B ∈ V := by
    apply cover (C ∪ B.image j)
    · have bound : B.card ≤ r := by
        have h := few S K hp B hb
        nlinarith
      exact (card_union_le _ _).trans
        ((Nat.add_le_add_left (card_image_le.trans bound) _).trans right)
    · intro x y same
      have eq := readY x y (fun i hi => same i (mem_union_left _ hi))
      have sub : B ⊆ S := mem_powerset.mp (mem_filter.mp hb).1
      have p : ∏ i ∈ B, f x i = ∏ i ∈ B, f y i :=
        prod_congr rfl (fun i hi => single i (sub hi) x y
          (same (j i) (mem_union_right _ (mem_image_of_mem j hi))))
      unfold t
      rw [eq,p]
  have fst : (fun x => (a * X x).re) ∈ V := by
    apply cover A left
    intro x y same
    rw [readX x y same]
  have split : (fun x => score a (X x) (Y x * trim S K (f x))) =
      (fun x => (a * X x).re) - (∑ B ∈ kept S K, t B) := by
    funext x
    simp only [score,mul_sub,Complex.sub_re,trim,mul_sum,Complex.re_sum,Pi.sub_apply,
      Finset.sum_apply,t]
  rw [split]
  exact V.sub_mem fst (V.sum_mem part)

end Bridge251
#print axioms Bridge251.few_positions
