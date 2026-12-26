import OmissionWeight

/-!
Apply the local potential to a whole tree of omissions. The reference
sum y may be a finite prefix. The final lower bound is the only
hypothesis required on the reference height.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Finset

def base (y : ℝ) (i : ℕ) := walk ∅ y i - p i

def offset (A : Finset ℕ) (y t : ℝ) (i : ℕ) := walk A t i - walk ∅ y i

def weight (y : ℝ) (A : Finset ℕ) :=
  ∏ i ∈ A, odds (base y i) (base y (i+1))

variable {y t : ℝ} {n i : ℕ} {A : Finset ℕ}

theorem base_step (y : ℝ) (i : ℕ) : base y (i+1) = 2*base y i - g i := by
  simp only [base,walk,notMem_empty,if_false,g,
    Nat.cast_sub (p_strictMono.monotone (Nat.le_succ i))]
  ring

theorem base_lt (y : ℝ) (i : ℕ) : base y (i+1) < 2*base y i := by
  rw [base_step]
  exact sub_lt_self _ (by exact_mod_cast g_pos i : 0 < (g i:ℝ))

theorem base_pos (h : 0 < base y n) (hi : i ≤ n) : 0 < base y i := by
  induction hi using Nat.decreasingInduction with
  | self => exact h
  | of_succ j _ ih => linarith only [base_lt y j,ih]

theorem weight_pos (h : 0 < base y n) (s : A ⊆ range n) : 0 < weight y A := by
  apply prod_pos
  intro j hj
  have a : j < n := mem_range.mp (s hj)
  exact odds_pos (base_pos h a.le) (base_pos h a) (base_lt _ _)

theorem child_compare (h : 0 < base y (i+1)) (s : A ⊆ range i) (t : ℝ) :
    weight y A * gauge (base y (i+1)) (offset A y t (i+1)) +
    weight y (insert i A) * gauge (base y (i+1)) (offset (insert i A) y t (i+1)) ≤
    weight y A * gauge (base y i) (offset A y t i) := by
  have ha : i ∉ A := fun e => notMem_range_self (s e)
  have same : walk (insert i A) t i = walk A t i := by
    have e : excess (insert i A) t i = excess A t i :=
      same_input (fun j hj => by simp [hj.ne])
    exact sub_left_inj.mp e
  have a : offset A y t (i+1) = 2*offset A y t i := by
    simp only [offset,walk,ha,notMem_empty,if_false]
    ring
  have b : offset (insert i A) y t (i+1) = offset A y t i - base y i := by
    simp only [offset,walk,mem_insert_self,if_true,same,notMem_empty,if_false,base]
    ring
  have c : weight y (insert i A) =
      odds (base y i) (base y (i+1)) * weight y A := prod_insert ha
  have l := base_pos h (Nat.le_succ i)
  have q := mul_le_mul_of_nonneg_left (gauge_step l h (base_lt y i) (offset A y t i))
    (weight_pos l s).le
  rw [a,b,c]
  linarith only [q]

theorem weighted_tree (h : 0 < base y n) (t : ℝ) :
    ∑ A ∈ (range n).powerset, weight y A * gauge (base y n) (offset A y t n)
      ≤ gauge (base y 0) (t-y) := by
  induction n with
  | zero => simp [weight,offset,walk]
  | succ i ih =>
    rw [range_add_one,sum_powerset_insert notMem_range_self,← sum_add_distrib]
    apply le_trans _ (ih (base_pos h (Nat.le_succ i)))
    exact sum_le_sum fun A ha => child_compare h (mem_powerset.mp ha) t

end Zero251
#print axioms Zero251.weight_pos
#print axioms Zero251.child_compare
#print axioms Zero251.weighted_tree
