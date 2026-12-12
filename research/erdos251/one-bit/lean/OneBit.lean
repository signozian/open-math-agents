import Rough

/-!
One Boolean forecast tested on two finite samples. For all sufficiently
late bands a rational value would force a difference of more than one
percentage point. Both the bit and the sampling rule use only finite
integer arithmetic. The unbounded sequence of small differences is open.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Filter
open BandLength251 (length)
open Boundary251 (multiplier)

/-- Half the width, scaled by the measured average gap in the band. -/
def calibratedHalf (j : ℕ) := 7*length j/(12*2^j)+1

/-- An alternative needing only j as the scale parameter. -/
def fixedHalf (j : ℕ) := 2*j/5

theorem calibrated (j : ℕ) (hj : 18000 ≤ j) :
    Calibrated j (calibratedHalf j) := by
  let L := length j
  let N := (2:ℕ)^j
  have high := BandLength251.lower_length j (by omega)
  have size : (1000:ℝ)*N ≤ L := by
    have big := mul_le_mul_of_nonneg_left (show (18000:ℝ) ≤ j by exact_mod_cast hj)
      (Nat.cast_nonneg (α:=ℝ) N)
    change (N:ℝ)*j ≤ 18*L at high
    linarith only [big,high]
  have low : 7*L ≤ 12*N*calibratedHalf j := by
    have eq := Nat.mod_add_div (7*L) (12*N)
    have small := Nat.mod_lt (7*L) (show 0 < 12*N by unfold N; positivity)
    change 7*L ≤ 12*N*(7*L/(12*N)+1)
    rw [Nat.mul_add]
    omega
  have up : 12*N*calibratedHalf j ≤ 7*L+12*N := by
    change 12*N*(7*L/(12*N)+1) ≤ 7*L+12*N
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have x : 7*(L:ℝ) ≤ 12*N*(calibratedHalf j:ℝ) := by exact_mod_cast low
  have y : 12*(N:ℝ)*(calibratedHalf j:ℝ) ≤ 7*L+12*N := by exact_mod_cast up
  rw [Calibrated,show (2:ℝ)^j=N by simp [N]]
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · change (L:ℝ) ≤ _
    linarith only [x,show (0:ℝ) ≤ L by positivity]
  · change _ ≤ (117/200)*(L:ℝ)
    linarith only [y,size,show (0:ℝ) ≤ L by positivity]

theorem fixed_calibrated (j : ℕ) (hj : 18000 ≤ j)
    (lo : (692:ℝ)*j*2^j ≤ 1000*length j)
    (hi : 1000*(length j:ℝ) ≤ 694*j*2^j) :
    Calibrated j (fixedHalf j) := by
  have a : (399:ℝ)*j ≤ 1000*fixedHalf j := by
    exact_mod_cast (show 399*j ≤ 1000*fixedHalf j by unfold fixedHalf;omega)
  have b : 5*(fixedHalf j:ℝ) ≤ 2*j := by
    exact_mod_cast (show 5*fixedHalf j ≤ 2*j by unfold fixedHalf;omega)
  have n : (0:ℝ) ≤ 2^j := by positivity
  have yes : 0 < fixedHalf j := by unfold fixedHalf;omega
  refine ⟨yes,?_,?_⟩
  · linarith only [hi,mul_le_mul_of_nonneg_right a n,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) n]
  · linarith only [lo,mul_le_mul_of_nonneg_right b n,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) n]

theorem eventual (fail : ¬ (type_of% @Erdos251.erdos_251)) :
    ∀ᶠ j : ℕ in atTop, ∀ (a : ℕ) (S : Finset ℕ), Calibrated j a → Covers j S →
      2*S.card ≤ 3*2^j → proportion j a (band j)+1/100 < proportion j a S := by
  filter_upwards [eventually_ge_atTop 32,Advantage251.eventually_huge 150000,
    Advantage251.scheduled_integral fail] with j hj big int
  intro a S cal cover thin
  have size : 150000 ≤ multiplier j := by exact_mod_cast big.le
  exact subset_lower _ _ _ hj cal cover thin size int

def DifferenceSmall : Prop :=
  ∀ M : ℕ, ∃ j ≥ M, proportion j (calibratedHalf j) (sample j) ≤
    proportion j (calibratedHalf j) (band j) + 1/100

theorem pinned (hw : DifferenceSmall) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 (eventual fail)
  obtain ⟨j,hj,weak⟩ := hw (max L 18000)
  obtain ⟨cover,thin⟩ := proper j (by omega)
  exact (not_lt_of_ge weak) (hL _ (by omega) _ _ (calibrated j (by omega)) cover thin)

/-- The normalized comparison needs no assumption on the actual number
of survivors. Its denominator on the left is 3N/2 throughout. -/
def NormalizedSmall : Prop :=
  ∀ M : ℕ, ∃ j ≥ M, normalized j (calibratedHalf j) (survivors j (fixedCut j)) ≤
    proportion j (calibratedHalf j) (band j) + 1/100

theorem fixed_cut_pinned (hw : NormalizedSmall) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((Advantage251.eventually_huge 150000).and
    (Advantage251.scheduled_integral fail))
  obtain ⟨j,hj,weak⟩ := hw (max L 18000)
  obtain ⟨big,int⟩ := hL j (by omega)
  have size : 150000 ≤ multiplier j := by exact_mod_cast big.le
  exact (not_lt_of_ge weak) (normalized_lower j _ _ (by omega) (calibrated j (by omega))
    (fixed_cover j) size int)

/-- The last variant has a prescribed width and a prescribed cutoff.
The two span comparisons and the sample size are finite conditions. -/
def PresetSmall : Prop :=
  ∀ M : ℕ, ∃ j ≥ M,
    (692:ℝ)*j*2^j ≤ 1000*length j ∧ 1000*(length j:ℝ) ≤ 694*j*2^j ∧
    2*(survivors j (fixedCut j)).card ≤ 3*2^j ∧
    proportion j (fixedHalf j) (survivors j (fixedCut j)) ≤
      proportion j (fixedHalf j) (band j)+1/100

theorem preset_pinned (hw : PresetSmall) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 (eventual fail)
  obtain ⟨j,hj,lo,hi,thin,weak⟩ := hw (max L 18000)
  exact (not_lt_of_ge weak) (hL _ (by omega) _ _
    (fixed_calibrated j (by omega) lo hi) (fixed_cover j) thin)

#print axioms Boolean251.calibrated
#print axioms Boolean251.eventual
#print axioms Boolean251.pinned
#print axioms Boolean251.fixed_cut_pinned
#print axioms Boolean251.preset_pinned
end Boolean251
