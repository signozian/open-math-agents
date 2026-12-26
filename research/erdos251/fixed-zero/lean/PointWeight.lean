import FiniteHeight

/-!
A weighted statistic at the fixed point a/d. Only masks with a
nonempty set of omissions among the first n positions participate.
-/
noncomputable section
namespace Zero251
open Erase251 Remote251 Filter Finset

def point (n d : ℕ) (a : ℤ) :=
  (range n).powerset.filter fun A =>
    A.Nonempty ∧ |(d:ℝ)*truncated A (2*n)-a| ≤ radius n/8

def center (n d : ℕ) (a : ℤ) (r : ℝ) :=
  ∑ A ∈ point n d a, r^A.card * weight (refSum n) A

variable {n d : ℕ} {a : ℤ} {r : ℝ}

theorem center_pos (h : 1/4 ≤ base (refSum n) n) (p : 0 ≤ r) :
    0 ≤ center n d a r := by
  exact sum_nonneg fun _ u => mul_nonneg (pow_nonneg p _)
    (weight_pos (by linarith only [h] : 0 < base (refSum n) n)
      (mem_powerset.mp (mem_filter.mp u).1)).le

theorem center_upper (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n)
    (p : 0 ≤ r) (q : r ≤ 1) {m : ℕ} (many : ∀ A ∈ point n d a, m ≤ A.card) :
    center n d a r ≤ r^m := by
  let t := ((a:ℝ)+radius n/8)/d
  have sub : point n d a ⊆ (range n).powerset.filter fun A =>
      truncated A (2*n) ≤ t ∧ t-truncated A (2*n) ≤ radius n/4 := by
    intro A ha
    obtain ⟨u,_,v⟩ := mem_filter.mp ha
    obtain ⟨l,b⟩ := abs_le.mp v
    have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
    have z := mul_le_mul_of_nonneg_right dp (radius_pos n).le
    refine mem_filter.mpr ⟨u,?_,?_⟩
    · rw [le_div_iff₀ (by positivity : (0:ℝ)<d)]
      linarith only [b]
    · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : (0:ℝ)<d)]
      linarith only [l,z]
  have pos {A : Finset ℕ} (u : A ⊆ range n) : 0 < weight (refSum n) A :=
    weight_pos (by linarith only [h] : 0 < base (refSum n) n) u
  have small : (∑ A ∈ point n d a, weight (refSum n) A) ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ ha _ =>
      (pos (mem_powerset.mp (mem_filter.mp ha).1)).le)) (interval_mass h t)
  apply le_trans _ (mul_le_of_le_one_right (pow_nonneg p m) small)
  rw [mul_sum]
  apply sum_le_sum
  intro A ha
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p q (many A ha))
    (pos (mem_powerset.mp (mem_filter.mp ha).1)).le

theorem center_limit (hd : 0 < d) (hx : Irrational classicalTotal) (p : 0 ≤ r)
    (q : r < 1) (a : ℤ) :
    Tendsto (fun n : ℕ => center n d a r) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [eventual_height hd] with n h
    exact hb.trans_le (center_pos (sample_height h.2.2) p)
  · intro b hb
    obtain ⟨m,small⟩ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one p q).eventually_lt_const hb).exists
    filter_upwards [eventual_height hd,orders_disappear hd hx m] with n h clean
    refine lt_of_le_of_lt (center_upper hd (sample_height h.2.2) p q.le ?_) small
    intro A ha
    obtain ⟨u,_,v⟩ := mem_filter.mp ha
    exact le_of_not_gt fun e => clean A (mem_powerset.mp u) e.le ⟨a,v⟩

end Zero251
#print axioms Zero251.center_pos
#print axioms Zero251.center_upper
#print axioms Zero251.center_limit
