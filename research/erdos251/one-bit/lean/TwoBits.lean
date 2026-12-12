import Margins

/-!
The two sample means are ordinary proportions of ones. The first
criterion uses one width. The second uses the average of two widths.
Neither uses an assumption on the distribution of true tail heights.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Filter
open BandLength251 (length)
open Boundary251 (multiplier)

def unitWidth (j : ℕ) := length j/(12*2^j)
def priorWidth (j : ℕ) := 23*j/400

theorem unit_scale (j : ℕ) (hj : 2160000 ≤ j) :
    Scale j (unitWidth j) := by
  let N := (2:ℕ)^j
  let L := length j
  have room := BandLength251.lower_length j (by omega)
  have size : 120000*N ≤ L := by
    have big := Nat.mul_le_mul_left N hj
    have high : N*j ≤ 18*L := by exact_mod_cast room
    linarith only [big,high]
  have np : 0 < 12*N := by unfold N; positivity
  have large : 10000 ≤ unitWidth j := by
    exact (Nat.le_div_iff_mul_le np).mpr (by linarith only [size])
  have lhs : 12*unitWidth j*N ≤ L := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have rhs : L ≤ 12*N*unitWidth j+12*N := by
    have rem := Nat.mod_add_div L (12*N)
    have small := Nat.mod_lt L np
    change L ≤ 12*N*(L/(12*N))+12*N
    omega
  have le : 10*L ≤ 121*unitWidth j*N := by
    linarith only [rhs,Nat.mul_le_mul_right N large,Nat.zero_le N]
  refine ⟨large,?_,?_⟩
  · exact_mod_cast lhs
  · have x : 10*(length j:ℝ) ≤ 121*unitWidth j*(2:ℝ)^j := by exact_mod_cast le
    linarith only [x]

theorem prior_scale (j : ℕ) (hj : 180000 ≤ j)
    (lo : (692:ℝ)*j*2^j ≤ 1000*length j)
    (hi : 1000*(length j:ℝ) ≤ 694*j*2^j) :
    Scale j (priorWidth j) := by
  have a : (574:ℝ)*j ≤ 10000*priorWidth j := by
    exact_mod_cast (show 574*j ≤ 10000*priorWidth j by unfold priorWidth;omega)
  have b : 400*(priorWidth j:ℝ) ≤ 23*j := by
    exact_mod_cast (show 400*priorWidth j ≤ 23*j by unfold priorWidth;omega)
  have n : (0:ℝ) ≤ 2^j := by positivity
  constructor
  · unfold priorWidth
    omega
  · linarith only [lo,mul_le_mul_of_nonneg_right b n,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) n]
  · linarith only [hi,mul_le_mul_of_nonneg_right a n,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) n]

def first (j a : ℕ) (S : Finset ℕ) := diff j (7*a) S
def paired (j a : ℕ) (S : Finset ℕ) := (diff j (6*a) S + diff j (9*a) S)/2

theorem margins (j a : ℕ) (S : Finset ℕ) (hj : 32 ≤ j)
    (cal : Scale j a) (cover : Covers j S) (thin : 2*S.card ≤ 3*2^j)
    (big : 150000 ≤ multiplier j) (integral : ∃ z : ℤ, (multiplier j:ℝ)*G 0=z) :
    1/50 < first j a S ∧ 2/25 < paired j a S := by
  have ap : 0 < a := by have := cal.large;omega
  have lp : 0 < (length j:ℝ) := lt_of_lt_of_le (by positivity) cal.lower
  have g (t : ℕ) := gain_le j a t S cal cover thin
  constructor
  · have h := single_margin j a S hj cal cover big integral
    apply (mul_lt_mul_iff_right₀ lp).mp
    unfold first
    linarith only [h,g (7*a)]
  · have h := double_margin j a S hj cal cover big integral
    apply (mul_lt_mul_iff_right₀ lp).mp
    unfold paired
    linarith only [h,g (6*a),g (9*a)]

theorem late_margins (fail : ¬ (type_of% @Erdos251.erdos_251)) :
    ∀ᶠ j : ℕ in atTop, ∀ (a : ℕ) (S : Finset ℕ), Scale j a → Covers j S →
      2*S.card ≤ 3*2^j → 1/50 < first j a S ∧ 2/25 < paired j a S := by
  filter_upwards [eventually_ge_atTop 32,Advantage251.eventually_huge 150000,
    Advantage251.scheduled_integral fail] with j hj big int
  intro a S cal cover thin
  exact margins _ _ _ hj cal cover thin (by exact_mod_cast big.le) int

def Small (j a : ℕ) (S : Finset ℕ) : Prop :=
  first j a S ≤ 1/50 ∨ paired j a S ≤ 2/25

theorem contradiction_of_small (j a : ℕ) (S : Finset ℕ)
    (big : 1/50 < first j a S ∧ 2/25 < paired j a S)
    (small : Small j a S) : False :=
  small.elim (not_le_of_gt big.1) (not_le_of_gt big.2)

def Rare : Prop :=
  ∀ M : ℕ, ∃ j ≥ M, Small j (unitWidth j) (sample j)

theorem two_thresholds (hw : Rare) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 (late_margins fail)
  obtain ⟨j,hj,weak⟩ := hw (max L 2160000)
  obtain ⟨cover,thin⟩ := proper j (by omega)
  exact contradiction_of_small _ _ _ (hL _ (by omega) _ _
    (unit_scale j (by omega)) cover thin) weak

/-- All parameters of this alternative are fixed at the start of the
band. The other three comparisons involve only finite counts. -/
def FixedRare : Prop :=
  ∀ M : ℕ, ∃ j ≥ M,
    (692:ℝ)*j*2^j ≤ 1000*length j ∧ 1000*(length j:ℝ) ≤ 694*j*2^j ∧
    2*(survivors j (fixedCut j)).card ≤ 3*2^j ∧
    Small j (priorWidth j) (survivors j (fixedCut j))

theorem fixed_thresholds (hw : FixedRare) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 (late_margins fail)
  obtain ⟨j,hj,lo,hi,thin,weak⟩ := hw (max L 180000)
  exact contradiction_of_small _ _ _ (hL _ (by omega) _ _
    (prior_scale j (by omega) lo hi) (fixed_cover j) thin) weak

#print axioms Boolean251.unit_scale
#print axioms Boolean251.prior_scale
#print axioms Boolean251.margins
#print axioms Boolean251.two_thresholds
#print axioms Boolean251.fixed_thresholds
end Boolean251
