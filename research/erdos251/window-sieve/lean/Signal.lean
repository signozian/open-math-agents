import Boundary
import Hybrid

/-!
A one-sided test using only previously observed prime gaps. Its value for
the next integer is fixed before the primality of that integer is inspected.
-/
noncomputable section
namespace Signal251
open Finset Remote251 Response251

/-- Bounded piecewise linear score and its integrated version. -/
def f (x : ℝ) : ℝ := if x ≤ 2/3 then 1 else if x ≤ 2 then 3*(2-x)/4 else 0
def F (x : ℝ) : ℝ := if x ≤ 0 then 0 else if x ≤ 2/3 then x else
  if x ≤ 2 then 4/3-3*(2-x)^2/8 else 4/3

def potential (x : ℝ) := f x + F x

theorem f_range (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 := by
  unfold f
  split_ifs <;> constructor <;> linarith

theorem F_range (x : ℝ) : 0 ≤ F x ∧ F x ≤ 4/3 := by
  unfold F
  split_ifs <;> constructor <;> nlinarith [sq_nonneg (2-x)]

theorem F_slope (x y : ℝ) (xy : x ≤ y) : 0 ≤ F y - F x ∧ F y - F x ≤ y-x := by
  unfold F
  split_ifs <;> constructor <;> nlinarith [sq_nonneg (2-x),sq_nonneg (2-y),
    sq_nonneg (x-2/3),sq_nonneg (y-2/3)]

theorem F_lower (x y : ℝ) (hx : 0 ≤ x) (xy : x ≤ y) :
    (y-x)*f y ≤ F y - F x := by
  unfold F f
  split_ifs <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x-2/3),sq_nonneg (2-x),
    sq_nonneg (y-2/3),mul_nonneg (sub_nonneg.mpr xy) hx]

theorem gain (x : ℝ) (hx : 0 ≤ x) :
    (2-x)/3 ≤ potential x - F (2*x) := by
  unfold potential f F
  split_ifs <;> nlinarith [sq_nonneg (x-5/9),sq_nonneg (x-23/27),
    sq_nonneg (2-x),sq_nonneg (x-2/3)]

/-- v is the predicted countdown before the current integer is tested. -/
def predict (a v : ℝ) := a*(F (v/a)-F ((v-1)/a))

theorem predict_range (a v : ℝ) (ha : 0 < a) : 0 ≤ predict a v ∧ predict a v ≤ 1 := by
  have p := F_slope ((v-1)/a) (v/a) (div_le_div_of_nonneg_right (by linarith) ha.le)
  unfold predict
  refine ⟨mul_nonneg ha.le p.1,(mul_le_mul_of_nonneg_left p.2 ha.le).trans ?_⟩
  field_simp
  linarith

theorem predict_high (a v : ℝ) (ha : 0 < a) (hv : 1 ≤ v) :
    f (v/a) ≤ predict a v := by
  have h := F_lower ((v-1)/a) (v/a) (div_nonneg (by linarith) ha.le)
    (div_le_div_of_nonneg_right (by linarith) ha.le)
  have he : v/a-(v-1)/a=1/a := by ring
  rw [he,one_div,inv_mul_le_iff₀ ha] at h
  exact h

theorem score_sum (a u : ℝ) (l : ℕ) :
    (∑ i ∈ range l, predict a (2*u-(i+1))) =
      a*(F ((2*u-1)/a)-F ((2*u-l-1)/a)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,predict,Nat.cast_succ,show 2*u-((l:ℝ)+1)=2*u-l-1 by ring]
    ring

#print axioms Signal251.gain
#print axioms Signal251.predict_range
#print axioms Signal251.predict_high
#print axioms Signal251.score_sum
end Signal251
