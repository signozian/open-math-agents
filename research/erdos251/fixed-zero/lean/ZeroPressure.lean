import RowPotential

/-!
A strict lower bound from the finite table excludes every mask
of at most k omissions, including the original list.
-/
noncomputable section
namespace Zero251
open Finset Remote251 Erase251

variable {n d L c v : ℕ} {F : ℕ → ℕ → ℕ}

theorem Table.bound (cert : Table n d L c v F) {A : Finset ℕ} {z : ℤ}
    (h : baseline A d n (p (2*n-1)) z) :
    v ≤ d*p (2*n-1) + c*A.card := by
  have x := cert.total h
  have sub : (range n).filter (· ∈ A) ⊆ A := fun i hi => (mem_filter.mp hi).2
  unfold chargeAt at x
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ c] at x
  exact x.trans (Nat.add_le_add (price_budget h) (Nat.mul_le_mul_left c (card_le_card sub)))

theorem Table.miss (cert : Table n d L c v F) {k : ℕ}
    (space : k ≤ n) (cost : 8*d*cap n ≤ 2^(n-k))
    (win : d*p (2*n-1) + c*k < v)
    {A : Finset ℕ} (sub : A ⊆ range (2*n)) (small : A.card ≤ k) :
    ¬ Hit n d A := by
  rintro ⟨z,hz⟩
  have r : n ≤ kept A (2*n) := by rw [kept_eq _ _ sub]; omega
  have a : n-k ≤ kept A (2*n) - n := by rw [kept_eq _ _ sub]; omega
  have t : 8*d*cap n ≤ 2^(kept A (2*n)-n) :=
    cost.trans (Nat.pow_le_pow_right (by decide) a)
  have h := path_bounds sub hz t r (by omega : n ≤ 2*n) (kept_small _ _)
  exact win.not_ge ((cert.bound h).trans (Nat.add_le_add_left (Nat.mul_le_mul_left c small) _))

theorem Table.none (cert : Table n d L c v F) {k : ℕ}
    (space : k ≤ n) (cost : 8*d*cap n ≤ 2^(n-k))
    (win : d*p (2*n-1) + c*k < v)
    {j : ℕ} (small : j ≤ k) : Zero251.count p n j d = 0 := by
  rw [count_eq p n j d (fun _ _ => rfl),card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro A ha
  obtain ⟨⟨sub,eq⟩,_,hit⟩ := mem_sample.mp ha
  exact cert.miss space cost win sub (eq.le.trans small) hit

theorem forced_empty {a : ℤ} (grid : (d:ℝ)*classicalTotal = a)
    (cost : 8*d*cap n ≤ 2^n) : Hit n d ∅ := by
  have ref : front ∅ (2*n) = classicalTotal :=
    (unchanged (Nat.zero_le _) (fun i _ _ => notMem_empty _)).trans (front_zero _)
  have len : kept ∅ (2*n) = 2*n := by simp [kept_eq _ _ (empty_subset _)]
  obtain ⟨l,u⟩ := stop_cap ∅ n
  rw [ref,len,show radius (2*n)=radius n*radius n by rw [← radius_sum,two_mul]] at u
  rw [ref] at l
  have q : (d:ℝ)*cap n*radius n ≤ 1/8 := by
    have p : (8:ℝ)*d*cap n ≤ 2^n := by exact_mod_cast cost
    rw [radius,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [p]
  refine ⟨a,?_⟩
  rw [← grid]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right q (radius_pos n).le,
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d)]
  · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) l,radius_pos n]

def PressureTest : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n L c v : ℕ, ∃ F : ℕ → ℕ → ℕ,
    Table n d L c v F ∧ 8*d*cap n ≤ 2^n ∧ d*p (2*n-1) < v

theorem pressure_pinned (h : PressureTest) : type_of% @Erdos251.erdos_251 := by
  have u : Irrational classicalTotal := by
    by_contra no
    obtain ⟨q,hq⟩ := exists_rat_of_not_irrational no
    obtain ⟨n,L,c,v,F,cert,cut,win⟩ := h q.den q.den_pos
    have eq : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
      rw [hq,Rat.cast_def]
      field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
    exact cert.miss (k:=0) (Nat.zero_le _) (by simpa using cut)
      (by simpa using win) (empty_subset _) (le_refl 0) (forced_empty eq cut)
  change Irrational total
  rw [classicalTotal_eq] at u
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast u)

end Zero251
#print axioms Zero251.Table.bound
#print axioms Zero251.Table.miss
#print axioms Zero251.Table.none
#print axioms Zero251.forced_empty
#print axioms Zero251.pressure_pinned
