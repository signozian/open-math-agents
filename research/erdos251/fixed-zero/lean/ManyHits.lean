import BinomialDecay

/-!
Rationality forces a large explicit family of hits even with
a mandatory omission in the first half. Omit the very first
prime and choose all other omissions beyond a protected interval.
-/
noncomputable section
namespace Zero251
open Remote251 Erase251 Finset

theorem choose_cut (m r j : ℕ) :
    (m+r).choose (j+1) ≤ m.choose (j+1) + r*(m+r).choose j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : (m+r).choose j ≤ (m+(r+1)).choose j := Nat.choose_le_choose _ (by omega)
    rw [← Nat.add_assoc,Nat.choose_succ_succ,Nat.succ_mul]
    rw [← Nat.add_assoc] at h
    rw [Nat.succ_eq_add_one j]
    have t := Nat.mul_le_mul_left r h
    omega

variable {n k b d : ℕ}

theorem Safe.reserve (s : Safe n k b d) :
    n.choose (k-1) ≤ 2*(n-(b+1)).choose (k-1) := by
  by_cases l : k ≤ 1
  · simp [show k-1=0 by omega]
  have t := choose_cut (n-(b+1)) (b+1) (k-2)
  have space := s.space
  rw [Nat.sub_add_cancel (by omega : b+1 ≤ n),show k-2+1=k-1 by omega] at t
  have h := s.binomial_step (by omega : k-2 < k)
  rw [show k-2+1=k-1 by omega] at h
  have p := s.depth
  have u := Nat.mul_le_mul_right (n.choose (k-2)) (show 2*(b+1) ≤ 32*b^2 by nlinarith)
  rw [mul_assoc] at u
  omega

theorem first_value {A : Finset ℕ} (h : 0 ∈ A) :
    front A 1 = 2*classicalTotal - p 0 := by
  have a := jumped h
  rw [front_zero,kept] at a
  change front A 1 = _ at a
  have t : T 0 = classicalTotal := by simp [T,pre,classicalTotal_eq]
  rw [G,t,pow_zero,div_one] at a
  linarith only [a]

theorem Safe.protected_hit (s : Safe n k b d) {a : ℤ}
    (grid : (d:ℝ)*classicalTotal = a)
    {A : Finset ℕ} (sub : A ⊆ range (2*n)) (size : A.card = k)
    (first : 0 ∈ A) (later : ∀ i ∈ A, i ≠ 0 → n+b+1 ≤ i) :
    Hit n d A := by
  have h := s.space
  have hk := s.omit_one
  have cut : n+b+1 ≤ 2*n := by omega
  have zero : A.filter (· < n+b+1) = {0} := by
    ext i
    rw [mem_filter,mem_singleton]
    exact ⟨fun hi => Classical.byContradiction fun z => hi.2.not_ge (later i hi.1 z),
      fun eq => by subst i; exact ⟨first,by omega⟩⟩
  have l := sizes A (n+b+1)
  rw [order,zero,card_singleton] at l
  have len : kept A (n+b+1) = n+b := by omega
  have val : front A (n+b+1) = 2*classicalTotal - p 0 :=
    (unchanged (by omega : 1 ≤ n+b+1)
      (fun i ge lt mem => lt.not_ge (later i mem (by omega)))).trans (first_value first)
  have hi := (mul_le_mul_of_nonneg_left (front_cap sub cut)
    (Nat.cast_nonneg (α:=ℝ) d)).trans (s.discount len.ge)
  have lo := mul_le_mul_of_nonneg_left (Zero251.monotone A cut) (Nat.cast_nonneg (α:=ℝ) d)
  have rh := s.terminal_discount sub size
  have rl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (stop_cap A n).1
  rw [val] at hi lo
  refine ⟨2*a - (d:ℤ)*p 0,?_⟩
  push_cast
  rw [← grid]
  exact abs_le.mpr ⟨by linarith only [hi,lo,rh,rl,radius_pos n],
    by linarith only [hi,lo,rh,rl,radius_pos n]⟩

end Zero251
#print axioms Zero251.Safe.reserve
#print axioms Zero251.Safe.protected_hit
