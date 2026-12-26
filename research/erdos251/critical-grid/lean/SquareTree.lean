import SquareWeight

/-!
Lift the normalized comparison to the tree on the actual prime list.
The entire row of weighted potentials is controlled by one real number.
-/
noncomputable section
namespace Limit251
open Remote251 Erase251 Zero251 Finset

def ratio (y : ℝ) (i : ℕ) := base y (i+1)/(2*base y i)
def mass (y : ℝ) (A : Finset ℕ) := ∏ i ∈ A, boost (ratio y i)
def share (y t : ℝ) (A : Finset ℕ) (i : ℕ) :=
  psi (offset A y t i / base y i)

variable {n i : ℕ} {A : Finset ℕ} {y t : ℝ}

theorem ratio_bounds (h : 0 < base y (i+1)) : 0 < ratio y i ∧ ratio y i < 1 := by
  have a := base_pos h (Nat.le_succ i)
  exact ⟨div_pos h (by positivity),(div_lt_one (by positivity)).mpr (base_lt _ _)⟩

theorem ratio_gain (h : 0 < base y (i+1)) :
    (1+ratio y i/4)*odds (base y i) (base y (i+1)) ≤ boost (ratio y i) := by
  have e : odds (base y i) (base y (i+1)) = (1-ratio y i)/(1+2*ratio y i) := by
    have l := base_pos h (Nat.le_succ i)
    unfold odds ratio
    field_simp
  rw [e]
  exact boost_gain (ratio_bounds h).1 (ratio_bounds h).2

theorem mass_pos (h : 0 < base y n) (s : A ⊆ range n) : 0 < mass y A := by
  apply prod_pos
  intro j hj
  have b := ratio_bounds (base_pos h (show j+1 ≤ n from mem_range.mp (s hj)))
  exact boost_pos b.1 b.2

theorem full_gain (h : 0 < base y n) (s : A ⊆ range n) :
    (∏ i ∈ A, (1+ratio y i/4)) * weight y A ≤ mass y A := by
  unfold weight mass
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro j hj
    have b := base_pos h (show j+1 ≤ n from mem_range.mp (s hj))
    have u := (ratio_bounds b).1
    exact mul_nonneg (by positivity) (odds_pos (base_pos b (Nat.le_succ j)) b (base_lt _ _)).le
  · exact fun j hj => ratio_gain (base_pos h (show j+1 ≤ n from mem_range.mp (s hj)))

theorem vertex (h : 0 < base y (i+1)) (s : A ⊆ range i) (t : ℝ) :
    mass y A * share y t A (i+1) +
    mass y (insert i A) * share y t (insert i A) (i+1) ≤
    mass y A * share y t A i := by
  have ha : i ∉ A := fun e => notMem_range_self (s e)
  have same : walk (insert i A) t i = walk A t i := by
    have e : excess (insert i A) t i = excess A t i :=
      same_input (fun j hj => by simp [hj.ne])
    exact sub_left_inj.mp e
  have l := base_pos h (Nat.le_succ i)
  have a : offset A y t (i+1)/base y (i+1) = offset A y t i/base y i/ratio y i := by
    have e : offset A y t (i+1) = 2*offset A y t i := by
      simp only [offset,walk,ha,notMem_empty,if_false]
      ring
    rw [e,ratio]
    field_simp
  have b : offset (insert i A) y t (i+1) / base y (i+1) =
      (offset A y t i/base y i-1)/(2*ratio y i) := by
    have e : offset (insert i A) y t (i+1) = offset A y t i - base y i := by
      simp only [offset,walk,mem_insert_self,if_true,same,notMem_empty,if_false,base]
      ring
    rw [e,ratio]
    field_simp
  have c : mass y (insert i A) = boost (ratio y i) * mass y A := prod_insert ha
  obtain ⟨p,q⟩ := ratio_bounds h
  have z := mul_le_mul_of_nonneg_left (psi_rule p q (offset A y t i/base y i)) (mass_pos l s).le
  unfold share
  rw [a,b,c]
  linarith only [z]

theorem whole (h : 0 < base y n) (t : ℝ) :
    ∑ A ∈ (range n).powerset, mass y A * share y t A n ≤ psi ((t-y)/base y 0) := by
  induction n with
  | zero => simp [mass,share,offset,walk]
  | succ i ih =>
    rw [range_add_one,sum_powerset_insert notMem_range_self,← sum_add_distrib]
    apply le_trans _ (ih (base_pos h (Nat.le_succ i)))
    exact sum_le_sum fun A ha => vertex h (mem_powerset.mp ha) t

end Limit251
#print axioms Limit251.full_gain
#print axioms Limit251.vertex
#print axioms Limit251.whole
