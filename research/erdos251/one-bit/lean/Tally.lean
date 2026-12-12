import Duration

/-!
Comparison between the true heights and the bit computed from earlier
primes. All later observations are taken over precisely the same band.
-/

noncomputable section
namespace Boolean251
open Finset Remote251 Response251 Spectrum251

def charge (k d e : ℕ) := G e/((2:ℝ)^k/d)

def recorded (a k d e : ℕ) := bit a (deadline e k d) (g e)
def occupied (a k d e : ℕ) := duration a (deadline e k d) (g e)
def targets (a s l : ℕ) := ∑ i ∈ range l, openHeight a (s+i+1)
def hits (a k d s l : ℕ) := ∑ i ∈ range l, recorded a k d (s+i)
def flags (a k d s l : ℕ) := ∑ i ∈ range l, occupied a k d (s+i)
def costs (k d s l : ℕ) := ∑ i ∈ range l, charge k d (s+i)

theorem charge_nonnegative (k d e : ℕ) : 0 ≤ charge k d e :=
  div_nonneg (G_pos _).le (by positivity)

theorem comparison (k d e : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    deadline e k d=⌊2*G e⌋₊ ∨ 1 ≤ charge k d e := by
  by_cases small : G e < (2:ℝ)^k/d
  · left
    rw [deadline,Predictor251.predicted e k d he hd integral small]
  · right
    rw [charge,one_le_div (by positivity)]
    exact not_lt.mp small

theorem hit_lower (a k d e : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    openHeight a (e+1)-charge k d e ≤ recorded a k d e := by
  unfold recorded
  rcases comparison k d e he hd integral with eq|cost
  · rw [eq,final_bit]
    exact sub_le_self _ (charge_nonnegative _ _ _)
  · linarith only [cost,(height_range a (e+1)).2,(bit_range a (deadline e k d) (g e)).1]

theorem day_upper (a k d e : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    occupied a k d e ≤ (a:ℝ)*openHeight a (e+1) +
        (potential a (e+1)-potential a e) + 2*a*charge k d e := by
  unfold occupied
  have cmp := true_duration a e
  have low : 0 ≤ duration a ⌊2*G e⌋₊ (g e) :=
    sum_nonneg fun _ _ => (bit_range _ _ _).1
  rcases comparison k d e he hd integral with eq|cost
  · rw [eq]
    exact cmp.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (charge_nonnegative _ _ _)))
  · have c := mul_le_mul_of_nonneg_left cost (show (0:ℝ) ≤ 2*a by positivity)
    linarith only [cmp,low,c,duration_le a (deadline e k d) (g e)]

theorem hits_lower (a k d s l : ℕ) (hs : k ≤ s) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    targets a s l-costs k d s l ≤ hits a k d s l := by
  unfold targets costs hits
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => hit_lower a k d (s+i) (by omega) hd integral

theorem flags_upper (a k d s l : ℕ) (hs : k ≤ s) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    flags a k d s l ≤ (a:ℝ)*(targets a s l + 2*costs k d s l + 2) := by
  have upper := sum_le_sum (s:=range l) (fun i _ =>
    day_upper a k d (s+i) (by omega) hd integral)
  have change :
      (∑ i ∈ range l, (potential a (s+i+1)-potential a (s+i))) =
        potential a (s+l)-potential a s := by
    simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => potential a (s+i)) l
  rw [sum_add_distrib,sum_add_distrib,change,← Finset.mul_sum,← Finset.mul_sum] at upper
  unfold flags targets costs
  linarith only [upper,(potential_range a s).1,(potential_range a (s+l)).2]

theorem costs_low (j : ℕ) (hj : 8 ≤ j) :
    costs (width j) (Boundary251.multiplier j) (2^j) (2^j) ≤
      (2:ℝ)^j*(15/Boundary251.multiplier j) := by
  have sum : (∑ i ∈ range (2^j), G (2^j+i)) ≤ (budget j:ℝ) := by
    simpa only [Nat.add_zero] using band_mass j 0 hj (Nat.zero_le _)
  unfold costs charge
  rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right sum (by positivity)).trans (Advantage251.fine_error j hj)

#print axioms Boolean251.hits_lower
#print axioms Boolean251.flags_upper
#print axioms Boolean251.costs_low
end Boolean251
