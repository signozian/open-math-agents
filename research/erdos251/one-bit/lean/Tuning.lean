import Leading

/-!
A fully specified multiplier using only the number of ranks and the
length of the band. It is an integer multiple of the scheduled factorial.
No assertion about the asymptotic distribution of the primes is used.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Filter
open BandLength251 (length)
open Boundary251 (multiplier)

def adjust (j : ℕ) :=
  multiplier j * (50*2^(width j)*2^j/(219*length j*multiplier j))

theorem rounding (N L Q d : ℕ) (lp : 0 < L) (dp : 0 < d)
    (room : 219*(219*L*d) ≤ 50*Q*N) :
    let b := d*(50*Q*N/(219*L*d))
    0 < b ∧ 219*L*b ≤ 50*Q*N ∧ 5*Q*N ≤ 22*L*b := by
  let W := 219*L*d
  let A := 50*Q*N
  let k := A/W
  have pos : 0 < W := by unfold W; positivity
  have scale : 219 ≤ k := (Nat.le_div_iff_mul_le pos).mpr room
  have u : W*k ≤ A := Nat.mul_div_le _ _
  have v : A ≤ W*k + W := by
    have low := Nat.mod_lt A pos
    have eq := Nat.mod_add_div A W
    unfold k
    omega
  have big : 219*d ≤ d*k := by
    rw [mul_comm 219]
    exact Nat.mul_le_mul_left _ scale
  have cap := Nat.mul_le_mul_left L big
  change 0 < d*k ∧ 219*L*(d*k) ≤ A ∧ 5*Q*N ≤ 22*L*(d*k)
  refine ⟨Nat.mul_pos dp (by omega),?_,?_⟩
  · rw [← mul_assoc]
    exact u
  · change 50*Q*N ≤ 219*L*d*k+219*L*d at v
    linarith only [v,cap]

theorem enough (j : ℕ) (hj : 180000 ≤ j) (big : 150000 ≤ multiplier j) :
    219*(219*length j*multiplier j) ≤ 50*2^(width j)*2^j := by
  have endpoint : p (2*2^j) ≤ 32*2^j*j := by
    exact_mod_cast BandLength251.endpoint_bound j (by omega)
  have length0 : length j ≤ 32*2^j*j := (Nat.sub_le _ _).trans endpoint
  have a := Nat.mul_le_mul_right (multiplier j) length0
  have b := Nat.mul_le_mul_right (2^j) (Boundary251.wide j).le
  have c := Nat.mul_le_mul_right (j*multiplier j*2^j) big
  linarith only [a,b,c,Nat.zero_le (j*multiplier j*2^j)]

theorem settings (j : ℕ) (hj : 180000 ≤ j) (big : 150000 ≤ multiplier j) :
    0 < adjust j ∧ Tuned j (adjust j) := by
  have size := BandLength251.lower_length j (by omega)
  push_cast at size
  have jp : (180000:ℝ) ≤ j := by exact_mod_cast hj
  have height := mul_le_mul_of_nonneg_left jp (show (0:ℝ) < 2^j by positivity).le
  have base : (10000:ℝ)*2^j ≤ length j := by linarith only [height,size]
  have np : (0:ℝ) < 2^j := by positivity
  have lp : 0 < length j := by exact_mod_cast
    (show (0:ℝ) < length j by linarith only [base,np])
  obtain ⟨p,low,high⟩ := rounding (2^j) (length j) (2^(width j)) (multiplier j)
    lp (Boundary251.positive j) (enough _ hj big)
  change 0 < adjust j at p
  have a : 219*(length j:ℝ)*adjust j ≤ 50*(2:ℝ)^(width j)*2^j := by
    exact_mod_cast (show 219*length j*adjust j ≤ 50*2^(width j)*2^j from low)
  have b : 5*(2:ℝ)^(width j)*2^j ≤ 22*(length j:ℝ)*adjust j := by
    exact_mod_cast (show 5*2^(width j)*2^j ≤ 22*length j*adjust j from high)
  have le : (219/200)*(length j:ℝ) ≤ sizeUnit j (adjust j)*2^j := by
    unfold sizeUnit
    rw [div_mul_eq_mul_div ((2:ℝ)^width j),le_div_iff₀ (by positivity)]
    linarith only [a]
  refine ⟨p,?_,le,?_⟩
  · apply (mul_le_mul_iff_left₀ np).mp
    linarith only [le,base,np]
  · unfold sizeUnit
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [b]

/-- The scan is guaranteed to stop by p_N, where only primes remain. -/
def limited (j r z : ℕ) : Prop :=
  z ≤ p (2^j) ∧ 100*(survivors j z).card ≤ r*2^j

theorem limit_exists (j r : ℕ) (hj : 32 ≤ j) (hr : 100 ≤ r) :
    ∃ z, limited j r z :=
  ⟨p (2^j),le_rfl,by rw [stop_bound _ hj];exact Nat.mul_le_mul_right _ hr⟩

def firstLimit (j r : ℕ) : ℕ := by
  classical
  exact if h : 32 ≤ j ∧ 100 ≤ r then Nat.find (limit_exists j r h.1 h.2) else 0

def tested (j r : ℕ) := survivors j (firstLimit j r)

theorem limited_sample (j r : ℕ) (hj : 32 ≤ j) (hr : 100 ≤ r) :
    Covers j (tested j r) ∧ 100*(tested j r).card ≤ r*2^j := by
  classical
  unfold tested firstLimit
  rw [dif_pos (And.intro hj hr)]
  have ok := Nat.find_spec (limit_exists j r hj hr)
  exact ⟨survivors_cover _ _ ok.1,ok.2⟩

def MismatchSmall : Prop :=
  ∀ L : ℕ, ∃ j ≥ L,
    two j (adjust j) (tested j 109) ≤ 3/50 ∨
    three j (adjust j) (tested j 141) ≤ 1/40

theorem leading_pinned (hw : MismatchSmall) : type_of% @Erdos251.erdos_251 := by
  by_contra fail
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((Advantage251.eventually_huge 150000).and
    (Advantage251.scheduled_integral fail))
  obtain ⟨j,hj,bad⟩ := hw (max L 180000)
  obtain ⟨big,start⟩ := hL j (by omega)
  have h : 32 ≤ j := by omega
  obtain ⟨tp,cal⟩ := settings j (by omega) (by exact_mod_cast big.le)
  have int := multiple_integral j (adjust j) (dvd_mul_right _ _) start
  rcases bad with bad|bad
  · obtain ⟨cv,sz⟩ := limited_sample j 109 h (by decide)
    exact (not_lt_of_ge bad) (leading_two j _ _ h tp cal cv sz int)
  · obtain ⟨cv,sz⟩ := limited_sample j 141 h (by decide)
    exact (not_lt_of_ge bad) (leading_three j _ _ h tp cal cv sz int)

#print axioms Boolean251.settings
#print axioms Boolean251.limited_sample
#print axioms Boolean251.leading_pinned
end Boolean251
