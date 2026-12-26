import ZeroPressure

/-!
Stop at the nth retained label. An upper bound on every possible
stopping row gives a single certificate for every mask of size at
most k, regardless of its distribution among early and late ranks.
-/
namespace Zero251
open Finset Remote251 Erase251

theorem reach (A : Finset ℕ) (n m : ℕ) (h : n ≤ kept A m) :
    ∃ i ≤ m, kept A i = n := by
  induction m with
  | zero => exact ⟨0,le_rfl,le_antisymm (by simp [kept]) h⟩
  | succ m ih =>
    by_cases s : n ≤ kept A m
    · obtain ⟨i,a,b⟩ := ih s
      exact ⟨i,by omega,b⟩
    · have y : kept A (m+1) ≤ kept A m + 1 := by
        simp only [kept]
        split <;> omega
      exact ⟨m+1,le_rfl,by omega⟩

theorem hit_time {A : Finset ℕ} {n k : ℕ}
    (space : k ≤ n) (sub : A ⊆ range (2*n)) (small : A.card ≤ k) :
    ∃ j ≤ k, kept A (n+j) = n ∧ ((range (n+j)).filter (· ∈ A)).card = j := by
  obtain ⟨i,_,t⟩ := reach A n (2*n) (by rw [kept_eq _ _ sub]; omega)
  have a := size_eq A i
  have l := (card_le_card (inter_subset_right (s₁ := range i) (s₂ := A))).trans small
  refine ⟨(range i ∩ A).card,l,?_⟩
  have e : n+(range i ∩ A).card = i := by omega
  rw [e,show (range i).filter (· ∈ A) = range i ∩ A by ext x; simp]
  exact ⟨t,rfl⟩

variable {n k d L c v : ℕ} {F : ℕ → ℕ → ℕ}

def Stops (n k L c : ℕ) (F : ℕ → ℕ → ℕ) :=
  ∀ j ≤ k, ∀ x ≤ L, F (n+j) x ≤ c*(k-j)

theorem Table.moving (cert : Table (n+k) d L c v F) (stops : Stops n k L c F)
    (space : k ≤ n) (cost : 8*d*cap n ≤ 2^(n-k))
    (win : d*p (2*n-1) + c*k < v)
    {A : Finset ℕ} (sub : A ⊆ range (2*n)) (small : A.card ≤ k) :
    ¬ Hit n d A := by
  rintro ⟨z,hz⟩
  obtain ⟨j,hj,t,e⟩ := hit_time space sub small
  have r : n ≤ kept A (2*n) := by rw [kept_eq _ _ sub]; omega
  have a : n-k ≤ kept A (2*n) - n := by rw [kept_eq _ _ sub]; omega
  have u := cost.trans (Nat.pow_le_pow_right (by decide : 0 < 2) a)
  have h := path_bounds sub hz u r (by omega : n+j ≤ 2*n) t.le
  have x := cert.prefix h (by omega)
  unfold chargeAt at x
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,e,mul_comm j c] at x
  have b := price_budget h
  have q := stops j hj _ (min_le_right (height A d z (n+j)) L)
  have s : c*j+c*(k-j) = c*k := by rw [← Nat.mul_add,Nat.add_sub_of_le hj]
  omega

theorem Table.moving_zero (cert : Table (n+k) d L c v F) (stops : Stops n k L c F)
    (space : k ≤ n) (cost : 8*d*cap n ≤ 2^(n-k))
    (win : d*p (2*n-1) + c*k < v)
    {j : ℕ} (small : j ≤ k) : Zero251.count p n j d = 0 := by
  rw [count_eq p n j d (fun _ _ => rfl),card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨⟨sub,eq⟩,_,hit⟩ := mem_sample.mp ha
  exact cert.moving stops space cost win sub (eq.le.trans small) hit

end Zero251
#print axioms Zero251.hit_time
#print axioms Zero251.Table.moving
#print axioms Zero251.Table.moving_zero
