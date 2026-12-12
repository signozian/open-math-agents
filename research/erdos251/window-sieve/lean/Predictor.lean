import Signal
import Packets

/-!
Prime-only versus all-integer averages of a prediction calculated before
the corresponding integer is observed. A fixed positive separation under
rationality, with an explicit finite remainder.
-/
noncomputable section
namespace Predictor251
open Finset Remote251 Response251 Signal251

def earlier (e k d : ℕ) := back (e-k) k d 1

/-- The score is assigned at p_e+h from the k gaps ending at p_e. -/
def ballot (e k d : ℕ) (a : ℝ) (h : ℕ) :=
  predict a (2*earlier e k d - h)

def differential (e k d : ℕ) (a : ℝ) :=
  ballot e k d a (g e) - (∑ i ∈ range (g e), ballot e k d a (i+1))/a

def excess (s l k d : ℕ) (a : ℝ) := ∑ i ∈ range l, differential (s+i) k d a

theorem ballot_valid (e k d : ℕ) (a : ℝ) (h : ℕ) (ha : 0 < a) :
    0 ≤ ballot e k d a h ∧ ballot e k d a h ≤ 1 :=
  predict_range _ _ ha

theorem integrated (e k d : ℕ) (a : ℝ) (ha : 0 < a) :
    differential e k d a = predict a (2*earlier e k d - g e) -
      (F ((2*earlier e k d-1)/a) - F ((2*earlier e k d-g e-1)/a)) := by
  unfold differential ballot
  simp only [Nat.cast_add,Nat.cast_one]
  rw [score_sum,mul_div_cancel_left₀ _ ha.ne']

theorem height_lower (e : ℕ) : 1 ≤ G (e+1) := by
  have two (m : ℕ) : 2 ≤ p m := by
    have := Nat.add_two_le_nth_prime m
    unfold p
    omega
  have odds (m : ℕ) : Odd (p (m+1)) :=
    (Nat.prime_nth_prime _).odd_of_ne_two
      ((lt_of_le_of_lt (two m) (p_strictMono (Nat.lt_succ_self m))).ne')
  obtain ⟨x,hx⟩ := odds e
  obtain ⟨y,hy⟩ := odds (e+1)
  have diff : (2:ℝ) ≤ g (e+1) := by
    have lt : p (e+1) < p (e+1+1) := p_strictMono (Nat.lt_succ_self (e+1))
    exact_mod_cast (show 2 ≤ g (e+1) by unfold g; omega)
  linarith only [diff,G_pos (e+1+1),G_succ (e+1)]

theorem predicted (e k d : ℕ) (he : k ≤ e) (hd : 0 < d)
    (integral : ∃ z : ℤ, (d:ℝ)*G 0=z)
    (size : G e < (2:ℝ)^k/d) :
    earlier e k d = G e := by
  obtain ⟨z,hz⟩ := integral
  obtain ⟨w,hw⟩ := phase_identity (e-k) k 1 d (by decide) hd
  rw [Nat.sub_add_cancel he,hz,Nat.cast_one,div_one,mul_one] at hw
  change G e - earlier e k d = _ at hw
  let v : ℤ := 2^(e-k)*z-w
  have eq : G e-earlier e k d = (2:ℝ)^k/d*(v:ℝ) := by
    unfold v
    push_cast
    exact hw
  have nn : 0 < earlier e k d := by
    have pos : 0 < residue (e-k) k d :=
      Nat.sub_pos_of_lt (Nat.mod_lt _ (by positivity))
    unfold earlier back
    positivity
  have high : earlier e k d ≤ (2:ℝ)^k/d := by
    unfold earlier back
    rw [Nat.cast_one,mul_one]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast (show residue (e-k) k d ≤ 2^k from Nat.sub_le _ _)) (by positivity)
  have zero : v = 0 := by
    rcases lt_trichotomy v 0 with neg | same | pos
    · have h : (v:ℝ) ≤ -1 := by exact_mod_cast (show v ≤ -1 by omega)
      have ht := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^k/d by positivity)
      linarith only [ht,eq,high,G_pos e]
    · exact same
    · have h : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
      have ht := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^k/d by positivity)
      linarith only [ht,eq,nn,size]
  rw [zero,Int.cast_zero,mul_zero] at eq
  linarith

theorem local_gain (e k d : ℕ) (a : ℝ) (he : k ≤ e) (hd : 0 < d) (ha : 0 < a)
    (room : 14*a ≤ (2:ℝ)^k/d) (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    (2-G e/a)/3 - 1/a + (potential (G (e+1)/a) - potential (G e/a)) ≤
    differential e k d a := by
  rw [integrated e k d a ha]
  by_cases small : G e < 14*a
  · rw [predicted e k d he hd integral (small.trans_le room),← G_succ]
    have r := predict_high a (G (e+1)) ha (height_lower e)
    have h := gain (G e/a) (div_nonneg (G_pos e).le ha.le)
    have front := (F_slope ((2*G e-1)/a) (2*G e/a)
      (div_le_div_of_nonneg_right (by linarith) ha.le)).1
    have last := (F_slope ((G (e+1)-1)/a) (G (e+1)/a)
      (div_le_div_of_nonneg_right (by linarith) ha.le)).2
    rw [show G (e+1)/a-(G (e+1)-1)/a=1/a by ring] at last
    rw [show 2*G e/a=2*(G e/a) by ring] at front
    unfold potential at *
    linarith only [front,last,r,h]
  · have large : 14 ≤ G e/a := by rw [le_div_iff₀ ha]; linarith
    have left := (predict_range a (2*earlier e k d-g e) ha).1
    have right := (F_range ((2*earlier e k d-g e-1)/a)).1
    have mid := (F_range ((2*earlier e k d-1)/a)).2
    unfold potential
    linarith only [large,left,right,mid,(F_range (G (e+1)/a)).2,(f_range (G (e+1)/a)).2,
      (F_range (G e/a)).1,(f_range (G e/a)).1,show (0:ℝ) ≤ 1/a by positivity]

/-- A bound using just c further prime positions. -/
def span (s l c : ℕ) : ℝ :=
  (p (s+l+c):ℝ)-p s + (100*((p (s+l+c):ℝ)+8)^2)/2^c

theorem finite_mass (s l c : ℕ) :
    (∑ i ∈ range l, G (s+i)) ≤ span s l c := by
  have id (r : ℕ) : (∑ i ∈ range r, G (s+i)) = T (s+r) - T s := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,ih,← Nat.add_assoc,Packet251.T_succ,G]
      ring
  have lt : (p (s+l):ℝ) ≤ p (s+l+c) := by
    exact_mod_cast p_strictMono.monotone (Nat.le_add_right (s+l) c)
  have last := div_le_div_of_nonneg_right (terminal_bound (s+l+c))
    (show (0:ℝ) ≤ 2^c by positivity)
  have top := Hybrid251.one_span (s+l) c
  have pos := G_pos s
  rw [id,span]
  unfold G at top pos last
  linarith only [pos,top,last,lt]

theorem finite_lower (s l k d c : ℕ) (a : ℝ) (hs : k ≤ s) (hd : 0 < d) (ha : 0 < a)
    (room : 14*a ≤ (2:ℝ)^k/d) (integral : ∃ z : ℤ, (d:ℝ)*G 0=z) :
    (2*(l:ℝ)-span s l c/a)/3 - l/a - 7/3 ≤ excess s l k d a := by
  have step (i : ℕ) : (2-G (s+i)/a)/3 - 1/a +
      (potential (G (s+i+1)/a) - potential (G (s+i)/a)) ≤ differential (s+i) k d a :=
    local_gain (s+i) k d a (by omega) hd ha room integral
  have total := sum_le_sum (s := range l) (fun i _ => step i)
  have telesc : (∑ i ∈ range l, (potential (G (s+i+1)/a) - potential (G (s+i)/a))) =
      potential (G (s+l)/a) - potential (G s/a) := by
    clear total
    induction l with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,show s+(i+1)=s+i+1 by omega]
      linarith only [ih]
  rw [sum_add_distrib,telesc,sum_sub_distrib,← Finset.sum_div,sum_sub_distrib,← Finset.sum_div,
      sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at total
  have budget := div_le_div_of_nonneg_right (finite_mass s l c) ha.le
  rw [show (l:ℝ)*(1/a)=l/a by ring] at total
  unfold potential at total
  unfold excess
  linarith only [total,budget,(f_range (G (s+l)/a)).1,(F_range (G (s+l)/a)).1,
    (f_range (G s/a)).2,(F_range (G s/a)).2]

/-- Every ingredient is finite, including the calibration span. -/
def WeakPrediction : Prop := ∀ d : ℕ, 0 < d →
  ∃ (s l k c : ℕ) (a : ℝ), k ≤ s ∧ 0 < a ∧ 14*a ≤ (2:ℝ)^k/d ∧
    excess s l k d a < (2*(l:ℝ)-span s l c/a)/3 - l/a - 7/3

theorem pinned (hw : WeakPrediction) : type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    have r : ∃ z : ℤ, (x.den:ℝ)*G 0=z := by
      refine ⟨x.num - x.den*(p 0:ℤ),?_⟩
      rw [G,T,pow_zero,one_mul,pre,← classicalTotal_eq,hx,Rat.cast_def]
      push_cast
      field_simp [show (x.den:ℝ)≠0 by exact_mod_cast x.den_nz]
      ring
    obtain ⟨s,l,k,c,a,hs,ha,room,score⟩ := hw _ x.den_pos
    exact (not_lt_of_ge (finite_lower s l k x.den c a hs x.den_pos ha room r)) score
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

#print axioms Predictor251.finite_mass
#print axioms Predictor251.finite_lower
#print axioms Predictor251.pinned

#print axioms Predictor251.predicted
#print axioms Predictor251.local_gain
end Predictor251
