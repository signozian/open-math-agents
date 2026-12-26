import FirstDistance

/-!
Each omission records the preceding retained length exactly if short
and its residue modulo b otherwise. A collision between codes then
forces two missed positions at least b clock ticks apart.
-/
noncomputable section
namespace Zero251
open Finset Erase251 Remote251

def letter (b j : ℕ) : ℕ := if j < b then j else b + j % b

theorem small_letter {b : ℕ} (hb : 0 < b) (j : ℕ) : letter b j < 2*b := by
  unfold letter
  have := Nat.mod_lt j hb
  split <;> omega

theorem same_letter {b i j : ℕ} (hi : i < j) (eq : letter b i = letter b j) :
    b ≤ i ∧ i+b ≤ j := by
  unfold letter at eq
  have h : i % b = j % b := by split_ifs at eq <;> omega
  have sm : b ≤ i := by split_ifs at eq <;> omega
  have e : Nat.ModEq b j i := h.symm
  exact ⟨sm,le_of_not_gt (fun l => hi.not_ge (e.le_of_lt_add l))⟩

def slot (E : Finset ℕ) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ i ∈ E, order E i = r then h.choose-r else 0

def code (b m : ℕ) (hb : 0 < b) (E : Finset ℕ) : Fin m → Fin (2*b) :=
  fun r => ⟨letter b (slot E r),small_letter hb _⟩

theorem recover_slot {E : Finset ℕ} {i : ℕ} (hi : i ∈ E) :
    slot E (order E i) = i - order E i := by
  classical
  have h : ∃ j ∈ E, order E j = order E i := ⟨i,hi,rfl⟩
  unfold slot
  rw [dif_pos h,order_inj h.choose_spec.1 hi h.choose_spec.2]

theorem sizes (A : Finset ℕ) (i : ℕ) :
    kept A i + order A i = i := by
  have e : A.filter (· < i) = range i ∩ A := by
    ext j
    simp [and_comm]
  rw [order,e,size_eq]

theorem prefix_ord {i n : ℕ} (A : Finset ℕ) (h : i ≤ n) :
    order (early n A) i = order A i := by
  have e : (early n A).filter (· < i) = A.filter (· < i) := by
    ext j
    simp only [early,mem_filter]
    exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,x.2.trans_le h⟩,x.2⟩⟩
  exact congrArg card e

theorem code_at {A : Finset ℕ} {b i m n : ℕ} (hb : 0 < b) (h : i ∈ early n A)
    (hm : order (early n A) i < m) :
    (code b m hb (early n A) ⟨order (early n A) i,hm⟩).val = letter b (kept A i) := by
  change letter b (slot (early n A) (order (early n A) i)) = _
  rw [recover_slot h,prefix_ord A (mem_filter.mp h).2.le]
  have := sizes A i
  congr 1
  omega

end Zero251
#print axioms Zero251.same_letter
#print axioms Zero251.recover_slot
#print axioms Zero251.code_at
