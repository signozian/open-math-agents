import RankInterval

/-!
All pairs are tested at the same integer zero. The unconditional
upper bound is the number of equal terminal gaps times the size
of the fixed multiplier menu. Pairs include the diagonal.
-/
noncomputable section
namespace Carry251
open Remote251 Finset
open Classical

def sample (Q r : ℕ) := row Q r ×ˢ row Q r

def equalGap (Q : ℕ) (v : ℕ × ℕ) := g (v.1+size Q) = g (v.2+size Q)

def twins (Q r : ℕ) := (sample Q r).filter (equalGap Q)

def hits (Q a : ℕ) (v : ℕ × ℕ) :=
  (menu Q).filter fun t => score Q (a*t) v.1-target Q (a*t) v.2=0

def observed (Q a r : ℕ) :=
  ∑ v ∈ sample Q r, (hits Q a v).card

def baseline (Q r : ℕ) := (twins Q r).card*(menu Q).card

variable {Q a r : ℕ} {v : ℕ × ℕ}

theorem Scale.partition (h : Scale Q a) (w : Window Q r) (u : v ∈ sample Q r) :
    (hits Q a v).card =
       if equalGap Q v then (menu Q).card-(missing Q a v.1).card else 0 := by
  have b := w.right (mem_product.mp u).1
  have c := w.right (mem_product.mp u).2
  have eq : hits Q a v = (menu Q).filter fun t =>
      equalGap Q v ∧ ¬ Odd (symbol Q (a*t) (v.1+1)) := by
    ext t
    simp only [hits,mem_filter,sub_eq_zero]
    by_cases y : t ∈ menu Q
    · obtain ⟨l,o⟩ := mem_Icc.mp y
      rw [h.match_iff l o (by omega : v.1 ≤ 16*Q) (by omega : v.2 ≤ 16*Q)]
      rfl
    · simp only [y,false_and]
  rw [eq]
  by_cases s : equalGap Q v
  · simp only [s,true_and,if_true]
    have x := card_filter_add_card_filter_not (s:=menu Q)
      (fun t => Odd (symbol Q (a*t) (v.1+1)))
    unfold missing
    omega
  · simp [s]

theorem Scale.observed_sum (h : Scale Q a) (w : Window Q r) :
    observed Q a r =
      ∑ v ∈ twins Q r, ((menu Q).card-(missing Q a v.1).card) := by
  rw [observed,twins,sum_filter]
  exact sum_congr rfl (fun _ p => h.partition w p)

theorem Scale.upper (h : Scale Q a) (w : Window Q r) :
    observed Q a r ≤ baseline Q r := by
  rw [h.observed_sum w]
  calc
    _ ≤ ∑ _v ∈ twins Q r, (menu Q).card :=
      sum_le_sum (fun _ _ => Nat.sub_le _ _)
    _ = baseline Q r := by rw [sum_const,smul_eq_mul,baseline]

theorem Scale.gain (h : Scale Q a) (w : Window Q r) (v : Active Q a r) :
    16*observed Q a r ≤ 15*baseline Q r := by
  rw [h.observed_sum w,mul_sum]
  calc
    _ ≤ ∑ _u ∈ twins Q r, 15*(menu Q).card := by
      refine sum_le_sum (fun u p => ?_)
      have t := v _ (mem_product.mp (mem_filter.mp p).1).1
      omega
    _ = 15*baseline Q r := by rw [sum_const,smul_eq_mul,baseline]; ring

theorem base_positive (q : 0 < Q) (r : ℕ) : 0 < baseline Q r := by
  have l : r ∈ row Q r := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have h : (r,r) ∈ twins Q r := mem_filter.mpr ⟨mem_product.mpr ⟨l,l⟩,rfl⟩
  rw [baseline,menu_size]
  exact Nat.mul_pos (card_pos.mpr ⟨_,h⟩) (by positivity)

end Carry251
#print axioms Carry251.Scale.partition
#print axioms Carry251.Scale.observed_sum
#print axioms Carry251.Scale.upper
#print axioms Carry251.Scale.gain
#print axioms Carry251.base_positive
