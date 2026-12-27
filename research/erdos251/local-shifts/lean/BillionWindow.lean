import PrimeAccumulator
import RemoteMasks

/-!
A purely finite hypothesis about consecutive primes and integer
codes. The prime scan and the code comparisons are external data.
The implication uses a short elementary lower bound for the rank.
-/
noncomputable section
namespace LocalShift251
open Remote251

def phaseCode (a b : ℕ) := code64 b (a+256-b)

theorem from_codes {a m : ℕ} (height : a+258 ≤ 2^60)
    (h : ∀ e : ℕ, 0 < e → e ≤ m → e ≤ a →
      2 < |phaseCode a a-phaseCode a (a-e)| ∧
      |phaseCode a a-phaseCode a (a-e)| + 2 < 2^64) :
    NoReturn a m := by
  apply separated_codes (phaseCode a)
  · intro b l _
    exact acc_limb (by omega : 256 ≤ a+256-b) (by omega)
  · intro e l t s
    exact apart_of_interval (h e l t s).1 (h e l t s).2

theorem lower_rank {a : ℕ} (h : 10^18 ≤ p a) :
    16000000000000000+1000000000 ≤ a := by
  let n : ℕ := 10^18
  have np : (1:ℝ)<n := by norm_num [n]
  have pn := Nat.monotone_primeCounting h
  rw [show Nat.primeCounting (p a) = a+1 from Prior.pi_nth _] at pn
  have pi : (n.primeCounting:ℝ) ≤ a+1 := by exact_mod_cast pn
  have c := Chebyshev.pi_ge n
  rw [div_le_iff₀ (Real.log_pos np)] at c
  have hn : (n:ℝ)+1 ≤ 2^60 := by norm_num [n]
  have t := Real.log_le_log (by positivity : 0 < (n:ℝ)+1) hn
  rw [Real.log_pow] at t
  rw [show ((60:ℕ):ℝ)=60 by norm_num] at t
  have y := (Real.log_le_log (by linarith : 0 < (n:ℝ))
    (by linarith : (n:ℝ) ≤ n+1)).trans t
  have l := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) n.primeCounting)
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have normal : (n:ℝ) = 1000000000000000000 := by norm_num [n]
  rw [normal] at c
  by_contra! short
  have b : (a:ℝ) < 16000000000000000+1000000000 := by exact_mod_cast short
  rw [normal] at t l
  linarith only [c,t,l,mul_le_mul_of_nonneg_right (pi.trans
    (show (a:ℝ)+1 ≤ 16000001000000001 by linarith only [b])) lp.le,lp]

theorem window_consequence {a : ℕ} (low : 10^18 ≤ p a)
    (height : a+258 ≤ 2^60)
    (h : ∀ e : ℕ, 0 < e → e ≤ 1000000000 → e ≤ a →
      2 < |phaseCode a a-phaseCode a (a-e)| ∧
      |phaseCode a a-phaseCode a (a-e)| + 2 < 2^64)
    {q : ℚ} (eq : classicalTotal = (q:ℝ)) {j D e : ℕ}
    (fact : q.den=2^j*D) (l : 0 < e) (dv : (D:ℤ) ∣ 2^e-1) :
    16000000000000000 < j ∨ 1000000000 < e := by
  have rank := lower_rank low
  by_cases p : e ≤ 1000000000
  · have v := (from_codes height h).period eq fact l p dv
    omega
  · omega

end LocalShift251
#print axioms LocalShift251.from_codes
#print axioms LocalShift251.lower_rank
#print axioms LocalShift251.window_consequence
