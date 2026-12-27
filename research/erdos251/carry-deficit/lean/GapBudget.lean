import GapFibers

/-!
The elementary rank inequality controls the sum of all terminal
gaps. At least half the ranks contribute one of 50000 small values.
-/
noncomputable section
namespace Carry251
open Remote251 Finset

variable {Q r : ℕ}

theorem gaps_total (a n : ℕ) :
    p a + (∑ i ∈ range n, g (a+i)) = p (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← add_assoc,ih,← Nat.add_assoc,g]
    exact Nat.add_sub_of_le (p_strictMono (Nat.lt_succ_self (a+n))).le

theorem endpoint_sum (Q r : ℕ) :
    p (r+size Q) + (∑ i ∈ row Q r, endGap Q i)=p (r+Q+size Q) := by
  rw [row,sum_Ico_eq_sum_range,show r+Q-r=Q by omega]
  simpa only [endGap,show ∀ i, r+size Q+i=r+i+size Q by intro i; omega]
    using gaps_total (r+size Q) Q

theorem Window.total_limit (w : Window Q r) (u : Q ≤ 16000000000000000) :
    ∑ i ∈ row Q r, endGap Q i ≤ 2^66 := by
  have l := w.end_le
  have c : p (r+Q+size Q) < 2^66 := by
    by_contra! t
    have b := rank_bound (t:=66) (by norm_num) t
    unfold size at b
    norm_num at b
    omega
  rw [← endpoint_sum] at c
  omega

theorem small_total (Q r : ℕ) :
    50000*Q ≤ (∑ i ∈ row Q r, endGap Q i) +
      50000*(∑ v ∈ range 50000, copies Q r v) := by
  have e := regroup Q r (range 50000) (fun _ => 1)
  simp only [mul_one] at e
  rw [e,mul_sum,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ row Q r, 50000 := by
      rw [sum_const,row_size,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum (fun i _ => ?_)
      simp only [mem_range]
      split_ifs <;> omega

theorem Window.many_twins (w : Window Q r) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) :
    5000000000000^2 ≤ (twins Q r).card := by
  have x := w.total_limit u
  have h := small_total Q r
  have b : 1500000000000000 ≤ ∑ v ∈ range 50000, copies Q r v := by
    norm_num at x
    omega
  have t := (Nat.pow_le_pow_left b 2).trans (small_values Q r 50000)
  norm_num at t ⊢
  omega

theorem Window.weight (w : Window Q r) (l : 3000000000000000 ≤ Q)
    (u : Q ≤ 16000000000000000) (v : ℕ) :
    5000000000000*copies Q r v ≤ (twins Q r).card := by
  have x := w.many_twins l u
  have y := copy_square Q r v
  rw [sq] at x y
  rcases le_total (copies Q r v) 5000000000000 with h|h
  · exact (Nat.mul_le_mul_left _ h).trans x
  · exact (Nat.mul_le_mul_right _ h).trans y

end Carry251
#print axioms Carry251.gaps_total
#print axioms Carry251.endpoint_sum
#print axioms Carry251.Window.total_limit
#print axioms Carry251.small_total
#print axioms Carry251.Window.many_twins
#print axioms Carry251.Window.weight
