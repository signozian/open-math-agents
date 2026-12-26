import ModularTest

/-!
Test the criterion by natural-number arithmetic on any supplied
function giving the first 2*n prime labels. No real comparison is
used by the finite count.
-/
namespace Zero251
open Finset Erase251 Remote251

def readWord (label : ℕ → ℕ) (A : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ∈ A then readWord label A i else 2*readWord label A i + label i

def count (label : ℕ → ℕ) (n k d : ℕ) : ℕ :=
  ((powersetCard k (range (2*n))).filter fun A =>
    (A.filter (· < n)).Nonempty ∧
    close (d*readWord label A (2*n)) (2^(2*n-k)) (8*2^n) = true).card

theorem read_eq (label : ℕ → ℕ) (A : Finset ℕ) (m : ℕ)
    (hl : ∀ i < m, label i = p i) : readWord label A m = closed A m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    rw [readWord,closed,ih (fun j hj => hl j (by omega)),hl i (by omega)]

theorem count_eq (label : ℕ → ℕ) (n k d : ℕ) (hl : ∀ i < 2*n, label i = p i) :
    count label n k d = (sample n k d).card := by
  unfold count
  apply congrArg Finset.card
  ext A
  rw [mem_filter,mem_powersetCard,mem_sample,read_eq label A _ hl]
  apply and_congr_right
  rintro ⟨sub,num⟩
  exact and_congr Iff.rfl (exact_check sub num)

def Shortfall :=
  ∀ d : ℕ, 0 < d → ∃ n k b : ℕ, Safe n k b d ∧
    2 * count p n k d < n.choose (k-1)

theorem finite_criterion : Irrational total ↔ Shortfall := by
  rw [pinned_iff]
  have e (n k d : ℕ) : count p n k d = (sample n k d).card :=
    count_eq _ _ _ _ (fun _ _ => rfl)
  simp only [Shortfall,Deficit,e]

theorem exact_target (shortfall : Shortfall) : type_of% @Erdos251.erdos_251 :=
  finite_criterion.mpr shortfall

end Zero251
#print axioms Zero251.count_eq
#print axioms Zero251.finite_criterion
#print axioms Zero251.exact_target
