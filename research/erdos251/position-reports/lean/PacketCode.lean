import Mathlib.Tactic

/-!
A Hamming cell, allowing an arbitrary prescribed syndrome.
A word is its set of active nonzero positions. Label zero means
that no position is changed.
-/
namespace Report251.Code
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def checksum (S : Finset G) : G := ∑ i ∈ S, i

def toggle (S : Finset G) (j : G) : Finset G :=
  if j = 0 then S else if j ∈ S then S.erase j else insert j S

theorem twice (S : Finset G) (j : G) : toggle (toggle S j) j = S := by
  by_cases e : j = 0
  · simp [toggle,e]
  by_cases h : j ∈ S
  · simp [toggle,e,h,insert_erase h]
  · simp [toggle,e,h]

theorem bits (S : Finset G) (j : G) (hs : 0 ∉ S) : 0 ∉ toggle S j := by
  by_cases e : j = 0
  · simp [toggle,e,hs]
  by_cases h : j ∈ S <;> simp [toggle,e,hs,h,Ne.symm e]

variable (binary : ∀ x : G, x+x = 0)
include binary

theorem update (S : Finset G) (j : G) : checksum (toggle S j) = checksum S + j := by
  by_cases e : j = 0
  · simp [toggle,e]
  unfold toggle checksum
  rw [if_neg e]
  by_cases h : j ∈ S
  · rw [if_pos h,← sum_erase_add S (fun x => x) h,add_assoc,binary,add_zero]
  · rw [if_neg h,sum_insert h,add_comm]

def choice (b : G) (S : Finset G) := checksum S + b
def center (b : G) (S : Finset G) := toggle S (choice b S)

theorem centered (b : G) (S : Finset G) : checksum (center b S) = b := by
  rw [center,update binary,choice,← add_assoc,binary,zero_add]

theorem chosen (b : G) (S : Finset G) (e : checksum S = b) (j : G) :
    choice b (toggle S j) = j := by
  rw [choice,update binary,e,add_right_comm,binary,zero_add]

theorem fiber (b : G) (S : Finset G) (e : checksum S = b) (j : G) :
    center b (toggle S j) = S := by
  rw [center,chosen binary _ S e j,twice]

def choices (b : G) (S : Finset G) (hs : 0 ∉ S) (e : checksum S = b) :
    G ≃ {W : Finset G // 0 ∉ W ∧ center b W = S} where
  toFun j := ⟨toggle S j,bits S j hs,fiber binary b S e j⟩
  invFun W := choice b W.val
  left_inv j := chosen binary b S e j
  right_inv W := by
    apply Subtype.ext
    change toggle S (choice b W.val) = W.val
    exact (congrArg (fun R => toggle R (choice b W.val)) W.property.2.symm).trans
      (twice W.val (choice b W.val))

end Report251.Code
#print axioms Report251.Code.centered
#print axioms Report251.Code.choices
