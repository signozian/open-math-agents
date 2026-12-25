import BernoulliSquare

/-!
Condition on h successes in the truncated product. The coefficient
for an additional set of n centered bits is a binomial partial sum.
The second moment lies between two explicit nonnegative sums.
-/
noncomputable section
namespace Joint251
open Finset

def partialWeight (a : ℝ) (M h n : ℕ) :=
  ∑ j ∈ range (h+1), if n+j ≤ M then a^j * (h.choose j:ℝ) else 0

theorem coefficient_bounds (a : ℝ) (ha : 0 ≤ a) (M h n : ℕ) :
    0 ≤ partialWeight a M h n ∧ partialWeight a M h n ≤ (1+a)^h ∧
    (n+h ≤ M → partialWeight a M h n = (1+a)^h) := by
  have e : (1+a)^h = ∑ j ∈ range (h+1), a^j * (h.choose j:ℝ) := by
    rw [add_comm,add_pow]
    simp
  rw [e,partialWeight]
  refine ⟨sum_nonneg fun i _ => ?_,sum_le_sum fun i _ => ?_,?_⟩
  · split <;> positivity
  · split <;> first | exact le_rfl | positivity
  · intro full
    refine sum_congr rfl fun j hj => if_pos ?_
    have := mem_range.mp hj
    omega

theorem partial_square (ι : Type*) [Fintype ι] [DecidableEq ι]
    (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (M h : ℕ) :
    let a := t*(1-p)
    let c := fun S : Finset ι => partialWeight a M h S.card
    let z := ∑ x : ι → Bool, probability p x * chaos p t c x ^ 2
    let main := ((1+a)^h)^2
    (main * ∑ S ∈ univ.filter (fun S : Finset ι => S.card+h ≤ M),
      variance p t ^ S.card) ≤ z ∧
      z ≤ main * (1 + variance p t)^Fintype.card ι := by
  intro a c z main
  have av : 0 ≤ a := mul_nonneg ht (sub_nonneg.mpr hp')
  have v : 0 ≤ variance p t := mul_nonneg (mul_nonneg (sq_nonneg _) hp) (sub_nonneg.mpr hp')
  have massSum : (1 + variance p t)^Fintype.card ι = ∑ S : Finset ι, variance p t ^ S.card := by
    have pow : (univ : Finset ι).powerset = univ := by ext; simp
    simpa only [prod_const,card_univ,pow] using
      (prod_one_add (f := fun _ : ι => variance p t) univ)
  unfold z
  rw [square_mean,massSum,mul_sum,mul_sum]
  constructor
  · rw [sum_filter]
    refine sum_le_sum fun S _ => ?_
    by_cases hs : S.card + h ≤ M
    · rw [if_pos hs,show c S = _ from (coefficient_bounds _ av M h S.card).2.2 hs]
    · rw [if_neg hs]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg v _)
  · refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg v _)
    obtain ⟨pos,bound,_⟩ := coefficient_bounds a av M h S.card
    exact pow_le_pow_left₀ pos bound 2

end Joint251
#print axioms Joint251.partial_square
