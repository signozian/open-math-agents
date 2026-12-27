import SmallOrders

/-!
One large omission order makes the final marker unusually close.
At a dyadic excursion of the factorial multiple this is impossible
simultaneously for every multiplier in the prescribed finite list.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

open Filter

variable {n d : ℕ} {A : Finset ℕ}

theorem many_error (s : A ⊆ range n) (t : d+1 ≤ A.card) :
    (d:ℝ)*|node n A n-reference n| ≤ 1/8 := by
  have u : 2*d ≤ 2^(d+1)*first n A := by
    have a := Nat.lt_two_pow_self (n:=d)
    have b := Nat.mul_le_mul a.le (show 1 ≤ first n A from first_pos n A)
    rw [pow_succ]
    have r := Nat.mul_le_mul_left 2 b
    simpa only [mul_one,mul_comm,mul_assoc,mul_left_comm] using r
  have v := mul_le_mul_of_nonneg_right
    (by exact_mod_cast u : (2:ℝ)*d ≤ 2^(d+1)*first n A) (abs_nonneg (node n A n-reference n))
  linarith only [v,final_error s t]

theorem final_cut (s : A ⊆ range n) (t : d+1 ≤ A.card)
    (cost : 16*d*cap n ≤ 2^n) (v : first n A ∣ d) :
    ∃ z : ℤ, |2^n*((d:ℝ)*classicalTotal)-z| < 1/4 := by
  obtain ⟨z,w⟩ := (node_first n A n).scale v
  have e := many_error s t
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),← abs_mul,mul_sub,w] at e
  obtain ⟨l,u⟩ := cut_error le_rfl (empty_subset (range n)) cost
  have r : 2^(kept ∅ n)*(front ∅ n-truncated ∅ (2*n)) = T n-reference n := by
    have a := normalized_word ∅ n
    rw [reference,refSum,expand_walk,mul_sub]
    linarith only [a]
  rw [r] at l u
  refine ⟨z+d*(pre n:ℤ),?_⟩
  rw [T,← classicalTotal_eq] at l u
  push_cast
  obtain ⟨a,b⟩ := abs_le.mp e
  rw [abs_lt]
  constructor <;> linarith only [l,u,a,b]

theorem all_first_grow (hx : Irrational classicalTotal) (B N : ℕ) :
    ∃ n ≥ N, ∀ A ⊆ range n, B < first n A := by
  let L := Nat.factorial B
  have p : 0 < L := Nat.factorial_pos _
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((eventual_height p).and (bounded_gone p hx L))
  obtain ⟨n,h,far⟩ := arbitrarily_far (hx.natCast_mul p.ne') (max N u)
  obtain ⟨h0,lo⟩ := hu n (by omega)
  refine ⟨n,by omega,?_⟩
  intro A s
  by_contra! le
  have v : first n A ∣ L := Nat.dvd_factorial (first_pos n A) le
  have t : L+1 ≤ A.card := Nat.lt_of_not_ge (fun e => lo A s e v)
  obtain ⟨z,w⟩ := final_cut s t h0.2.1 v
  exact w.not_ge (far z)

end Average251
#print axioms Average251.many_error
#print axioms Average251.final_cut
#print axioms Average251.all_first_grow
