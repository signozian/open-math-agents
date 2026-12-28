import HalfOpenArc

/-!
Average a translated half-open arc over a finite rational grid.
For the closed test we will compare with two such arcs using a
small multiplier that compensates for each translation.
-/
noncomputable section
namespace Projective251
open Finset Remote251 Erase251 Zero251 Limit251 Average251 Interval251
open Classical

def arcVisits (s : Finset ℤ) (x y r : ℝ) :=
  s.filter (fun j : ℤ => arc (j*x+y) r)

def visits (s : Finset ℤ) (x y r : ℝ) :=
  s.filter (fun j : ℤ => closedArc (j*x+y) r)

variable {K L : ℤ} {r x y u : ℝ}

theorem arc_sum_nat (s : Finset ℤ) (x y : ℝ)
    (h : 0 < K) (a : L ≤ K) (v : 2*(K:ℝ)*r=L) :
    (∑ i ∈ Ico 0 K, (arcVisits s x (y-(i:ℝ)/K) r).card) = s.card*L.toNat := by
  have c (s : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ j ∈ s, if p j then (1:ℕ) else 0 := by
    simp only [sum_boole,Nat.cast_id]
  simp only [arcVisits,c]
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ s, L.toNat := by
      refine sum_congr rfl fun j _ => ?_
      simp only [← add_sub_assoc,sum_boole,Nat.cast_id]
      exact arc_count h a v _
    _ = _ := by simp

theorem arc_sum (s : Finset ℤ) (x y : ℝ)
    (h : 0 < K) (p : 0 ≤ L) (a : L ≤ K) (v : 2*(K:ℝ)*r=L) :
    (∑ i ∈ Ico 0 K, ((arcVisits s x (y-(i:ℝ)/K) r).card:ℝ)) = (s.card:ℝ)*L := by
  rw [← Nat.cast_sum,arc_sum_nat s x y h a v,Nat.cast_mul]
  have w : (L.toNat:ℝ) = L := by exact_mod_cast Int.toNat_of_nonneg p
  rw [w]

theorem arc_shift {z : ℤ} (h : closedArc x r) (b : |y-z| < u) : arc (x+y) (r+u) := by
  obtain ⟨i,e⟩ := h
  refine ⟨i+z,?_⟩
  rw [Int.cast_add]
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,
    (abs_lt.mp b).1,(abs_lt.mp b).2]

theorem arc_back {z : ℤ} (h : arc x (r-u)) (b : |y-z| < u) : closedArc (x-y) r := by
  obtain ⟨i,l,v⟩ := h
  refine ⟨i-z,?_⟩
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith only [l,v,(abs_lt.mp b).1,(abs_lt.mp b).2]

end Projective251
#print axioms Projective251.arc_sum_nat
#print axioms Projective251.arc_sum
#print axioms Projective251.arc_shift
#print axioms Projective251.arc_back
