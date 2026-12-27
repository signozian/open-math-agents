import PartitionLoss
import BranchMass
import OddCollapse

/-!
A mask has a least positive multiplier satisfying the test with
twice the tolerance. This multiplier separates any two ordinary
hits, even when the nearest integers are different.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def Broad (n b : ℕ) (A : Finset ℕ) : Prop :=
  0 < b ∧ ∃ a : ℤ, |(b:ℝ)*truncated A (2*n)-a| ≤ radius n/4

theorem broad_exists (n : ℕ) (A : Finset ℕ) : ∃ b, Broad n b A := by
  refine ⟨2^(kept A (2*n)),by positivity,closed A (2*n),?_⟩
  rw [truncated]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity),sub_self,abs_zero]
  exact div_nonneg (radius_pos n).le (by norm_num)

def first (n : ℕ) (A : Finset ℕ) := Nat.find (broad_exists n A)

variable {b i j n D : ℕ} {A : Finset ℕ}

theorem first_spec (n : ℕ) (A : Finset ℕ) : Broad n (first n A) A :=
  Nat.find_spec (broad_exists n A)

theorem first_le (a : Broad n b A) : first n A ≤ b :=
  Nat.find_min' (broad_exists n A) a

theorem first_hit (h : 0 < i) (v : Hit n i A) : first n A ≤ i := by
  obtain ⟨a,e⟩ := v
  have p := radius_pos n
  exact first_le ⟨h,a,e.trans (by linarith only [p])⟩

theorem first_sep (h : i < j) (u : Hit n i A) (v : Hit n j A) :
    first n A ≤ j-i := by
  obtain ⟨a,x⟩ := u
  obtain ⟨c,y⟩ := v
  refine first_le ⟨Nat.sub_pos_of_lt h,c-a,?_⟩
  rw [Nat.cast_sub h.le,Int.cast_sub,abs_le]
  obtain ⟨l,r⟩ := abs_le.mp x
  obtain ⟨p,q⟩ := abs_le.mp y
  constructor <;> linarith only [l,r,p,q]

theorem packed (s : Finset ℕ) (a : ∀ i ∈ s, b ≤ i ∧ i ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → b ≤ j-i) :
    s.card*b ≤ D := by
  induction s using Finset.induction_on_max generalizing D with
  | empty => simp
  | @insert x s mx ih =>
    have u := a x (mem_insert_self _ _)
    have no : x ∉ s := fun w => lt_irrefl _ (mx _ w)
    have lim (i : ℕ) (hi : i ∈ s) : b ≤ i ∧ i ≤ x-b := by
      have z := h i (mem_insert_of_mem hi) x (mem_insert_self _ _) (mx _ hi)
      have k := mx _ hi
      exact ⟨(a i (mem_insert_of_mem hi)).1,by omega⟩
    have z := ih lim (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem no,add_mul,one_mul]
    omega

end Average251
#print axioms Average251.first_sep
#print axioms Average251.packed
