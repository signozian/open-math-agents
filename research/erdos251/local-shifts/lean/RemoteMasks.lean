import RemoteOrder

/-!
All bounded shifts of the original word, or of two masks with
different counts, inherit the same later nonreturn certificate.
-/
noncomputable section
namespace LocalShift251
open Finset Remote251 Erase251 Zero251

def jump (A : Finset ℕ) (n : ℕ) : ℤ :=
  2^A.card*((closed A n:ℤ)-pre n)

variable {a m n e : ℕ} {A B : Finset ℕ}

theorem multiply_front (s : A ⊆ range n) :
    (2:ℝ)^n*front A n = 2^A.card*2^n*classicalTotal+jump A n := by
  have b := card_le_card s
  rw [card_range] at b
  have t := Limit251.normalized_word A n
  have v := congrArg (fun x : ℝ => 2^A.card*x) t
  have r : A.card+kept A n=n := by rw [kept_eq _ _ s]; omega
  rw [← mul_assoc,← pow_add,r,T,← classicalTotal_eq] at v
  rw [jump]
  push_cast
  linarith only [v]

theorem NoReturn.masks (p : NoReturn a m)
    (s : A ⊆ range n) (t : B ⊆ range n) (c : A.card=B.card+e)
    (l : 0 < e) (b : e ≤ m) (k : n+A.card ≤ a) (z : ℤ) :
    (2:ℝ)^n*(front A n-front B n)≠z := by
  intro h
  apply p.forbid (b:=n+B.card) (by omega) l b (z-jump A n+jump B n)
  rw [mul_sub,multiply_front s,multiply_front t,c,pow_add] at h
  rw [pow_add]
  push_cast
  linarith only [h]

theorem billion_masks (p : NoReturn a 1000000000)
    (rank : 22000000000000000 ≤ a)
    (bound : n ≤ 11000000000000000)
    (s : A ⊆ range n) (t : B ⊆ range n) (l : B.card < A.card)
    (len : A.card ≤ B.card+1000000000) (z : ℤ) :
    (2:ℝ)^n*(front A n-front B n)≠z := by
  have g := card_le_card s
  rw [card_range] at g
  exact p.masks (e:=A.card-B.card) s t (by omega) (by omega) (by omega) (by omega) z

end LocalShift251
#print axioms LocalShift251.multiply_front
#print axioms LocalShift251.NoReturn.masks
#print axioms LocalShift251.billion_masks
