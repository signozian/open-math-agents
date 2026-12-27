import TailPredictor

/-!
Read only the part of the word strictly after the first omitted
prime. Neither its value nor the earlier prime labels are needed
to compute these two local quantities.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Erase251

def lengthFrom (A : Finset ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if a+i ∈ A then lengthFrom A a i else lengthFrom A a i+1

def readFrom (A : Finset ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if a+i ∈ A then readFrom A a i else 2*readFrom A a i+p (a+i)

variable {A : Finset ℕ} {j : ℕ}

theorem append_from (A : Finset ℕ) (a t : ℕ) :
    kept A (a+t) = kept A a+lengthFrom A a t ∧
    closed A (a+t) = 2^(lengthFrom A a t)*closed A a+readFrom A a t := by
  induction t with
  | zero => simp [lengthFrom,readFrom]
  | succ t ih =>
    rw [← Nat.add_assoc,kept,closed,lengthFrom,readFrom,ih.1,ih.2]
    by_cases h : a+t ∈ A
    · simp [h]
    · simp only [if_neg h,pow_succ]
      constructor <;> ring

theorem entire_prefix (c : ∀ i < j, i ∉ A) :
    kept A j=j ∧ closed A j=pre j := by
  induction j with
  | zero => simp [kept,closed,pre]
  | succ j ih =>
    obtain ⟨a,b⟩ := ih fun i h => c _ (by omega)
    simp only [kept,closed,pre,if_neg (c j (by omega)),a,b,and_self]

theorem recover_rest (c : ∀ i < j, i ∉ A) (h : j ∈ A) (t : ℕ) :
    kept A (j+1+t) = j+lengthFrom A (j+1) t ∧
    rest A (j+1+t) j (lengthFrom A (j+1) t) = readFrom A (j+1) t := by
  obtain ⟨a,b⟩ := entire_prefix c
  obtain ⟨f,g⟩ := append_from A (j+1) t
  rw [closed,if_pos h,b] at g
  rw [kept,if_pos h,a] at f
  refine ⟨f,?_⟩
  rw [rest,g]
  push_cast
  ring

end LocalShift251
#print axioms LocalShift251.append_from
#print axioms LocalShift251.entire_prefix
#print axioms LocalShift251.recover_rest
