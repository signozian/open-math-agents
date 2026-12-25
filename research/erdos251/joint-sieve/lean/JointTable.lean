import PriceDual
import CappedLaw

/-!
Normalize the dual coefficients by the cost of a set, then combine all
steps to construct a law under the one-step insertion bound.
-/
noncomputable section
namespace Joint251
open Finset Polynomial
open scoped Polynomial
open MarkedSieve (wt grid_positive)

theorem weight_pos {l : ℝ} (hl : 0 < l) (t : ℕ) : 0 < wt l t := by
  unfold wt
  positivity

theorem weight_split (l : ℝ) {j t : ℕ} (hj : j ≤ t) :
    wt l (t-j) * wt l j = (t.choose j:ℝ) * wt l t := by
  have e : (t.choose j:ℝ) * j.factorial * (t-j).factorial = t.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have a : (0:ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hj
  have b : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have c : (0:ℝ) < (t-j).factorial := by exact_mod_cast Nat.factorial_pos (t-j)
  have p : l^(t-j) * l^j = l^t := by rw [← pow_add,Nat.sub_add_cancel hj]
  unfold wt
  rw [← e]
  field_simp
  exact p

theorem normalize_entry {t j h : ℕ} {l : ℝ} (hl : 0 < l) (hj : h ≤ j)
    (jt : j ≤ t) (a : ℝ) :
    ((t-h).choose (j-h):ℝ) * (a / ((t.choose j:ℝ) * wt l t)) *
      ((t.descFactorial h:ℝ) * wt l t) = a * (j.descFactorial h:ℝ) := by
  have up : 0 < wt l t := weight_pos hl _
  have ch : (0:ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos jt
  have rel : (t.choose j:ℝ) * j.choose h = (t.choose h:ℝ) * (t-h).choose (j-h) := by
    exact_mod_cast Nat.choose_mul hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp
  linear_combination -a * rel

theorem make_table {K R q : ℕ} {l : ℝ} (hl : 0 < l) (qr : q ≤ R)
    (grid : Accepts q R l) : Nonempty (Table K R q l) := by
  by_cases empty : K ≤ R
  · refine ⟨⟨fun _ _ => 0,?_,?_⟩⟩
    · intro t ht
      obtain ⟨x,y⟩ := mem_Ioc.mp ht
      omega
    · simp
  have rk := lt_of_not_ge empty
  obtain ⟨a,rep,pay⟩ := priced_table hl.le qr rk grid
  let c (t j : ℕ) := a t j / ((t.choose j:ℝ)*wt l t)
  refine ⟨⟨c,?_,?_⟩⟩
  · intro t ht h hq
    have rt := (mem_Ioc.mp ht).1
    have fact : (0:ℝ) < t.descFactorial h := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp
        (show ¬ t < h by omega))
    have same := rep t ht (descPochhammer ℝ h) (by rw [descPochhammer_natDegree]; exact hq)
    simp_rw [descPochhammer_eval_eq_descFactorial] at same
    apply mul_right_cancel₀ (mul_pos fact (weight_pos hl t)).ne'
    rw [one_mul,sum_mul]
    conv_rhs => rw [← same]
    apply sum_subset_zero_on_sdiff
    · exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    · intro j hj
      obtain ⟨inR,out⟩ := mem_sdiff.mp hj
      have lo : j < h := by
        have := mem_range.mp inR
        by_contra! bad
        exact out (mem_Icc.mpr ⟨bad,by omega⟩)
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr lo]
    · intro j hj
      obtain ⟨le,hi⟩ := mem_Icc.mp hj
      exact normalize_entry hl le (hi.trans rt.le) (a t j)
  · intro j hj
    apply le_of_mul_le_mul_right _ (weight_pos hl j)
    rw [one_mul,sum_mul]
    refine le_trans (sum_le_sum fun t ht => ?_) (pay j hj)
    have jt : j ≤ t := hj.trans (mem_Ioc.mp ht).1.le
    have ch : (0:ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos jt
    have w := mul_pos ch (weight_pos hl t)
    change max (-c t j) 0 * wt l (t-j) * wt l j ≤ _
    rw [mul_assoc,weight_split l jt,max_mul_of_nonneg _ _ w.le,zero_mul,neg_mul]
    unfold c
    rw [div_mul_cancel₀ _ w.ne']

theorem bounded_law {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {r R : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (ht1 : t ≤ 1)
    (gate : (1+t)*(r+2*l*t) ≤ 2*t*R) (qr : r+1 ≤ R)
    (V : Submodule ℝ (Ω → ℝ)) (one : (fun _ => (1:ℝ)) ∈ V)
    (C : Finset ι → Ω → Prop) (nested : ∀ S U, S ⊆ U → ∀ x, C U x → C S x)
    (D : Finset ι → Ω → ℝ) (pos : ∀ T x, 0 ≤ D T x)
    (support : ∀ T x, ¬ C T x → D T x = 0)
    (norm : (∑ T, ∑ x, D T x) = 1)
    (insert_bound : ∀ U, ∀ f ∈ V, (∀ x, C U x → 0 ≤ f x) →
       (∑ T ∈ above U (U.card+1), mass (D T) f) ≤ l * mass (D U) f) :
    ∃ b : Finset ι → Ω → ℝ, (∀ T x, 0 ≤ b T x) ∧
      (∀ T x, b T x ≠ 0 → T.card ≤ R ∧ C T x) ∧ (∑ T, ∑ x, b T x) = 1 ∧
      ∀ f ∈ V, ∀ J : Finset ι, J.card ≤ r+1 →
        joint J (fun T => mass (b T) f) = joint J (fun T => mass (D T) f) := by
  obtain ⟨P⟩ := make_table (K := Fintype.card ι) hl qr
    (grid_positive l t r R hl.le ht ht1 gate qr)
  obtain ⟨b,nn,sp,eq⟩ := cap_law P hl.le V one C nested D pos support insert_bound
  refine ⟨b,nn,sp,?_,eq⟩
  rw [← total,eq _ one ∅ (by simp),total,norm]

end Joint251
#print axioms Joint251.make_table
#print axioms Joint251.bounded_law
