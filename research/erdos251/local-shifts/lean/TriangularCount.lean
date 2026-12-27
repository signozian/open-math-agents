import FirstLabel

/-!
Expose the coordinates in order. The permissible values may depend
in an arbitrary way on all earlier observations. This counts the
whole set at once, with no independence assumption.
-/
noncomputable section
namespace LocalShift251
open Finset

variable {n : ℕ}

abbrev Past (i : Fin n) := {j : Fin n // j < i} → ℤ

def readPast (x : Fin n → ℤ) (i : Fin n) : Past i := fun j => x j.val

theorem triangular (T : Finset (Fin n → ℤ)) (M : Fin n → ℕ)
    (S : (i : Fin n) → Past i → Finset ℤ)
    (cap : ∀ i p, (S i p).card ≤ M i)
    (ok : ∀ x ∈ T, ∀ i, x i ∈ S i (readPast x i)) :
    T.card ≤ ∏ i, M i := by
  classical
  have choices (i : Fin n) (p : Past i) : Nonempty (↥(S i p) ↪ Fin (M i)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe,Fintype.card_fin] using cap i p
  let f (i : Fin n) (p : Past i) := Classical.choice (choices i p)
  let c (x : ↥T) (i : Fin n) : Fin (M i) :=
    f i (readPast x.val i) ⟨x.val i,ok x.val x.property i⟩
  have decode {i : Fin n} {p q : Past i}
      (a : ↥(S i p)) (b : ↥(S i q)) (t : p=q) (g : f i p a=f i q b) :
      a.val=b.val := by
    subst q
    exact congrArg Subtype.val ((f i p).injective g)
  have inj : Function.Injective c := by
    intro x y h
    have same (t : ℕ) : ∀ i : Fin n, i.val < t → x.val i = y.val i := by
      induction t with
      | zero => exact fun i m => False.elim ((Nat.not_lt_zero i.val) m)
      | succ t ih =>
        intro i l
        have eq : readPast x.val i = readPast y.val i := by
          funext j
          exact ih j.val (by have b : j.val.val < i.val := j.property; omega)
        exact decode ⟨x.val i,ok x.val x.property i⟩
          ⟨y.val i,ok y.val y.property i⟩ eq (congrFun h i)
    exact Subtype.ext (funext fun i => same n i i.isLt)
  simpa only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin] using
    Fintype.card_le_of_injective c inj

end LocalShift251
#print axioms LocalShift251.triangular
