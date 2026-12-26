import EighthPower

/-!
Exact weighted enumeration of all prefixes with a variable attached
to each retained prime. Two evaluations bound the total contribution
of long and short prefixes by products of elementary factors.
-/
noncomputable section
namespace Limit251
open Finset Erase251 Zero251

def partition (y t : ℝ) (m : ℕ) :=
  ∑ A ∈ (range m).powerset, weight y A * t^(kept A m)

variable {m : ℕ} {y : ℝ}

theorem partition_step (y t : ℝ) (i : ℕ) :
    partition y t (i+1) = partition y t i * (odds (base y i) (base y (i+1)) + t) := by
  unfold partition
  rw [range_add_one,sum_powerset_insert notMem_range_self,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro A ha
  have sub := mem_powerset.mp ha
  have no : i ∉ A := fun e => notMem_range_self (sub e)
  have same : kept (insert i A) i = kept A i := by
    have a := size_eq (insert i A) i
    have e : range i ∩ insert i A = range i ∩ A := by
      rw [inter_comm,insert_inter_of_notMem notMem_range_self,inter_comm]
    rw [e] at a
    have b := size_eq A i
    omega
  have v : weight y (insert i A) =
      odds (base y i) (base y (i+1)) * weight y A := prod_insert no
  simp only [v,kept,no,if_false,mem_insert_self,if_true,same,pow_succ]
  ring

theorem partition_product (y t : ℝ) (m : ℕ) :
    partition y t m = ∏ i ∈ range m, (odds (base y i) (base y (i+1)) + t) := by
  induction m with
  | zero => simp [partition,weight,kept]
  | succ i ih => rw [partition_step,ih,prod_range_succ]

theorem loss_product (h : 0 < base y m) :
    partition y (3/4) m ^ 8 * base y m ^ 3 ≤
    base y 0 ^ 3 * ∏ i ∈ range m, defect (base y (i+1)/base y i) := by
  induction m with
  | zero => simp [partition,weight,kept]
  | succ i ih =>
    have p := base_pos h (Nat.le_succ i)
    have q := base_lt y i
    have b := loss_ratio p h q
    have d : 0 ≤ defect (base y (i+1)/base y i) := by
      exact le_trans (by positivity) (loss_at (div_pos h p) ((div_lt_iff₀ p).mpr q))
    rw [partition_step,mul_pow,prod_range_succ]
    have u := mul_le_mul_of_nonneg_left b (sq_nonneg ((partition y (3/4) i)^4))
    have v := mul_le_mul_of_nonneg_right (ih p) d
    linarith only [u,v]

theorem half_product (h : 0 < base y m) :
    partition y (1/2) m ^ 2 * base y m ≤ (3/4:ℝ)^(2*m) * base y 0 := by
  induction m with
  | zero => simp [partition,weight,kept]
  | succ i ih =>
    have p := base_pos h (Nat.le_succ i)
    have u := mul_le_mul_of_nonneg_left (budget_ratio p h) (sq_nonneg (partition y (1/2) i))
    have v := mul_le_mul_of_nonneg_right (ih p) (sq_nonneg (3/4:ℝ))
    rw [partition_step,mul_pow,Nat.mul_succ,pow_add]
    linarith only [u,v]

end Limit251
#print axioms Limit251.partition_step
#print axioms Limit251.partition_product
#print axioms Limit251.loss_product
#print axioms Limit251.half_product
