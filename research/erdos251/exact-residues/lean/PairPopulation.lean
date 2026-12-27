import QuotientSize

/-!
Two finite input conditions suffice for a uniform lower count on every
successful comparison. Both conditions use only ordinary integers and
a fixed neighborhood of the first shifted prime tail.
-/
noncomputable section
namespace Peak251
open Finset Remote251 Erase251
open Classical

def leftChoices (e : ℕ) (R : ℤ) :=
  (powersetCard (2*e) (range (4*e))).filter (fun A =>
    0 ∈ A ∧ (2:ℤ)^(e+1) ∣ (closed A (4*e):ℤ)-R ∧
    |scaled (closed A (4*e)) (2*e)-T 1| ≤ 1/4)

def rightChoices (e : ℕ) (Q : ℤ) :=
  (powersetCard (3*e) (range (4*e))).filter (fun B =>
    0 ∉ B ∧ 4*e-1 ∈ B ∧ (closed B (4*e):ℤ) = Q)

def hits (e : ℕ) :=
  ((range (4*e)).powerset ×ˢ (range (4*e)).powerset).filter fun z =>
    Pair e z.1 z.2 ∧ |comparison e z.1 z.2| ≤ 2^(6*e)

def Supplies (e l r : ℕ) : Prop :=
  (∀ R : ℤ, Odd R → l ≤ (leftChoices e R).card) ∧
  (∀ Q : ℤ, Odd Q → |scaled Q e-T 1| ≤ 1/2 → r ≤ (rightChoices e Q).card)

variable {e : ℕ} {A B : Finset ℕ} {Q K : ℤ}

theorem mem_hits :
    (A,B) ∈ hits e ↔ Pair e A B ∧ |comparison e A B| ≤ 2^(6*e) := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · rintro ⟨p,g⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr p.left_bound,
      mem_powerset.mpr p.right_bound⟩,p,g⟩

theorem hits_pos : 0 < (hits e).card ↔ Witness e := by
  rw [card_pos]
  constructor
  · rintro ⟨⟨A,B⟩,h⟩
    exact ⟨A,B,mem_hits.mp h⟩
  · rintro ⟨A,B,h⟩
    exact ⟨(A,B),mem_hits.mpr h⟩

theorem matching_hit (l : A ∈ leftChoices e (wanted e K))
    (r : B ∈ rightChoices e Q) (eq : solves e (closed A (4*e)) K Q)
    (good : |scalar e K| ≤ 2^(6*e)) : (A,B) ∈ hits e := by
  obtain ⟨a,first,_⟩ := mem_filter.mp l
  obtain ⟨b,right,last,x⟩ := mem_filter.mp r
  obtain ⟨s,c⟩ := mem_powersetCard.mp a
  obtain ⟨t,g⟩ := mem_powersetCard.mp b
  have o : Pair e A B := ⟨s,t,c,g,first,right,last⟩
  have h : delta e A B = K := by
    rw [delta,x]
    unfold solves at eq
    linarith only [eq]
  exact mem_hits.mpr ⟨o,by rw [pair_code o,h]; exact good⟩

end Peak251
#print axioms Peak251.hits_pos
#print axioms Peak251.matching_hit
