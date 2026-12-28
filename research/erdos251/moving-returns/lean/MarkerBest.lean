import MarkerSweep

/-!
Exact optimality over schedules, with the list written latest
rank first. A schedule may be chosen with knowledge of every row.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Markers

abbrev Bands := List (ℕ × ℕ)

def count : List Bands → (ℕ → ℕ) → ℕ
  | [],_ => 0
  | x::xs,F => count xs (fun i => F (i+1)) + if admits x (F 0) then 1 else 0

def optimum : List Bands → ℕ → ℕ
  | [] => fun _ => 0
  | x::xs => sweep (optimum xs) x

def Feasible (xs : List Bands) (h z : ℕ) :=
  ∃ F : ℕ → ℕ, Antitone F ∧ F 0 ≤ h ∧ z ≤ count xs F

theorem optimum_iff (xs : List Bands) (w : ∀ x ∈ xs, ordered x) :
    ∀ h z, z ≤ optimum xs h ↔ Feasible xs h z := by
  induction xs with
  | nil =>
    intro h z
    exact ⟨fun c => ⟨fun _ => 0,antitone_const,Nat.zero_le _,c⟩,
      fun ⟨_,_,_,l⟩ => l⟩
  | cons x xs ih =>
    have t := ih (fun y g => w y (List.mem_cons_of_mem _ g))
    have u : Monotone (optimum xs) := by
      intro a b y
      obtain ⟨F,p,v,r⟩ := (t a _).mp le_rfl
      exact (t b _).mpr ⟨F,p,v.trans y,r⟩
    intro h z
    rw [optimum,exact_step u (w x (by simp))]
    constructor
    · intro f
      have v : ∃ i ≤ h, z ≤ optimum xs i + if admits x i then 1 else 0 := by
        rcases f with g|⟨i,p,q,r⟩
        · exact ⟨h,le_rfl,g.trans (Nat.le_add_right _ _)⟩
        exact ⟨i,p,by rwa [if_pos q]⟩
      obtain ⟨i,p,q⟩ := v
      obtain ⟨F,a,b,c⟩ := (t i _).mp le_rfl
      let G : ℕ → ℕ := Nat.rec i (fun n _ => F n)
      have an : Antitone G := by
        apply antitone_nat_of_succ_le
        intro j
        cases j with
        | zero => exact b
        | succ j => exact a (Nat.le_succ j)
      exact ⟨G,an,p,q.trans (Nat.add_le_add_right c _)⟩
    · rintro ⟨F,a,b,c⟩
      rw [count] at c
      have k : count xs (fun i => F (i+1)) ≤ optimum xs (F 0) :=
        (t _ _).mpr ⟨_,fun _ _ v => a (Nat.succ_le_succ v),a (Nat.zero_le 1),le_rfl⟩
      split at c
      · exact Or.inr ⟨F 0,b,by assumption,by omega⟩
      · exact Or.inl ((show z ≤ optimum xs (F 0) by omega).trans (u b))

end Markers

end Parity251
#print axioms Parity251.Markers.optimum_iff
