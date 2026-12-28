import MarkerCount

/-!
Updating disjoint intervals from right to left implements the
maximum over one new rank. None of its intervals can contribute
twice to the same path.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Markers

def admits (x : List (ℕ × ℕ)) (h : ℕ) := ∃ z ∈ x, z.1 ≤ h ∧ h ≤ z.2

def ordered : List (ℕ × ℕ) → Prop
  | [] => True
  | (a,b)::x => a ≤ b ∧ (∀ z ∈ x, b < z.1) ∧ ordered x

def sweep (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [] => f
  | (a,b)::x => update (sweep f x) a b

variable {f : ℕ → ℕ} {n h z a b : ℕ} {x : List (ℕ × ℕ)}

theorem cons_iff : admits ((a,b)::x) n ↔ (a ≤ n ∧ n ≤ b) ∨ admits x n := by
  simp [admits]

theorem before (f : ℕ → ℕ) (x : List (ℕ × ℕ))
    (r : ∀ p ∈ x, n < p.1) : sweep f x n=f n := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    obtain ⟨a,b⟩ := p
    have k : n < a := r (a,b) (by simp)
    rw [sweep,update,if_neg k.not_ge]
    exact ih (fun t m => r t (List.mem_cons_of_mem _ m))

theorem exact_step (u : Monotone f) (v : ordered x) (h z : ℕ) :
    z ≤ sweep f x h ↔ z ≤ f h ∨ ∃ i ≤ h, admits x i ∧ z ≤ f i+1 := by
  induction x with
  | nil => simp [sweep,admits]
  | cons p x ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨m,l,w⟩ := v
    have y := before (n:=min h b) f x
      (fun p r => (min_le_right _ _).trans_lt (l p r))
    rw [sweep,update,y]
    constructor
    · intro t
      have g : z ≤ sweep f x h ∨ (a ≤ h ∧ z ≤ f (min h b)+1) := by
        split at t <;> omega
      rcases g with g|⟨d,k⟩
      · rcases (ih w).mp g with k|⟨i,p,q,r⟩
        · exact Or.inl k
        exact Or.inr ⟨i,p,cons_iff.mpr (Or.inr q),r⟩
      exact Or.inr ⟨min h b,min_le_left _ _,cons_iff.mpr
        (Or.inl ⟨le_min d m,min_le_right _ _⟩),k⟩
    · intro t
      have g : z ≤ sweep f x h ∨ (a ≤ h ∧ z ≤ f (min h b)+1) := by
        rcases t with e|⟨i,p,q,r⟩
        · exact Or.inl ((ih w).mpr (Or.inl e))
        rcases cons_iff.mp q with ⟨c,d⟩|y
        · exact Or.inr ⟨c.trans p,r.trans (Nat.add_le_add_right (u (le_min p d)) _)⟩
        exact Or.inl ((ih w).mpr (Or.inr ⟨i,p,y,r⟩))
      split <;> omega

end Markers

end Parity251
#print axioms Parity251.Markers.cons_iff
#print axioms Parity251.Markers.before
#print axioms Parity251.Markers.exact_step
