import ConsecutiveDrop

/-!
A single bound on the fourth part of a rank interval suffices to
control many sums of consecutive tail increments. Only previously
established elementary estimates for the actual primes are used.
-/
noncomputable section
namespace LocalShift251
open Remote251 Zero251 Erase251 Filter

theorem growing : StrictMono T := strictMono_nat_of_lt_succ fun i => by
  rw [← sub_pos,progress]
  exact G_pos i

theorem lookahead (a t : ℕ) :
    (2:ℝ)^t*(T a-p (a+t)) ≤ T (a+t)-p (a+t) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have p' : (p (a+t):ℝ) ≤ p (a+t+1) := by
      exact_mod_cast (p_strictMono (Nat.lt_succ_self (a+t))).le
    have q := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^t from one_le_pow₀ (by norm_num))
      (sub_nonneg.mpr p')
    rw [← Nat.add_assoc,pow_succ,orig (a+t)]
    linarith only [q,ih,p']

theorem far_bound :
    ∀ᶠ a : ℕ in atTop, T (3*a) ≤ (p (4*a):ℝ)+1 := by
  filter_upwards [polynomial_cut] with a t
  have start := lookahead (3*a) a
  rw [show 3*a+a=4*a by omega] at start
  have b : T (4*a) ≤ (2:ℝ)^a :=
    (growing.monotone (show 4*a ≤ 0+10*a by omega)).trans (t 0 (Nat.zero_le _))
  have w := start.trans ((sub_le_self _ (by positivity)).trans b)
  have v : T (3*a)-p (4*a) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^a)
    simpa using w
  linarith

def sizePerRank (r : ℕ) := p (4*r)/r+1

theorem size_compare {a r : ℕ} (h : a < r) (g : r ≤ a+a) :
    p (4*a)+1 ≤ 2*a*sizePerRank r := by
  have v := p_strictMono.monotone (show 4*a ≤ 4*r by omega)
  have k := Nat.mod_add_div (p (4*r)) r
  have u := Nat.mod_lt (p (4*r)) (by omega : 0 < r)
  apply le_trans _ (Nat.mul_le_mul_right (sizePerRank r) (show r ≤ 2*a by omega))
  rw [sizePerRank,Nat.mul_add,Nat.mul_one]
  omega

end LocalShift251
#print axioms LocalShift251.lookahead
#print axioms LocalShift251.far_bound
#print axioms LocalShift251.size_compare
