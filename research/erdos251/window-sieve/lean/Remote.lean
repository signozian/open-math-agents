import FormalConjectures.ErdosProblems.«251»

/-!
A remote interval certificate for the denominator of the prime dyadic series.
The Chebyshev bound, enclosure and Farey lemma are from Ico-NLE's R1,
which credits OrangeHeadz for prime growth.
Source: https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/reductions/Erdos251.erdos_251.R1.lean (via LTS Wiki)
The weighted prime-tail construction follows the previous PrimeGapOrbit formalization.
-/
noncomputable section
namespace Remote251
namespace Prior
/-- `π (p_n) = n + 1` for the `n`-th prime (zero indexed). -/
theorem pi_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
  have := Nat.primeCounting'_nth_eq n
  rw [Nat.primeCounting'] at this
  rw [this]

theorem log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- A polynomial bound for the `n`-th prime, from Chebyshev's lower bound for `π`. -/
theorem nth_prime_le (n : ℕ) : (Nat.nth Nat.Prime n : ℝ) ≤ 17 * ((n : ℝ) + 2) ^ 2 := by
  set p : ℕ := Nat.nth Nat.Prime n with hp
  have hp2 : 2 ≤ p := by
    have := Nat.add_two_le_nth_prime n
    omega
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge p
  rw [pi_nth n] at hpi
  rw [div_le_iff₀ hlogp] at hpi
  push_cast at hpi
  have hL : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog1 : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log ((p : ℝ) + 1) ≤ 2 * Real.sqrt ((p : ℝ) + 1) :=
    log_le_two_sqrt _ (by linarith)
  set s : ℝ := Real.sqrt ((p : ℝ) + 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (p : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  -- p * log 2 ≤ 2 * (n + 2) * s
  have h1 : (p : ℝ) * Real.log 2 ≤ 2 * ((n : ℝ) + 2) * s := by
    have h2 : ((n : ℝ) + 1) * Real.log (p : ℝ) ≤ ((n : ℝ) + 1) * (2 * s) :=
      mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by linarith)
    nlinarith
  -- hence 0.69 * p ≤ 2 * (n + 2) * s
  have h3 : 0.69 * (p : ℝ) ≤ 2 * ((n : ℝ) + 2) * s := by
    have : 0.69 * (p : ℝ) ≤ (p : ℝ) * Real.log 2 := by nlinarith
    linarith
  -- square
  have h4 : (0.69 * (p : ℝ)) ^ 2 ≤ (2 * ((n : ℝ) + 2) * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (2 * ((n : ℝ) + 2) * s) ^ 2 = 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) := by
    rw [← hs2]; ring
  rw [h5] at h4
  by_contra hcon
  rw [not_le] at hcon
  have hm : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
  -- 4 (n+2)^2 (p+1) < (4/17) p (p+1) ≤ (6/17) p^2 < 0.4761 p^2
  have h6 : 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) ≤ 4 / 17 * (p : ℝ) * ((p : ℝ) + 1) := by
    have : 4 * ((n : ℝ) + 2) ^ 2 ≤ 4 / 17 * (p : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  nlinarith

theorem enclosure (n : ℕ) :
    let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
    let e := 34 * (((n : ℝ) + 2)^2 + 2 * (n + 2) + 3) / 2 ^ n
    (∑ i ∈ Finset.range n, f i) ≤ ∑' i, f i ∧
      (∑' i, f i) ≤ (∑ i ∈ Finset.range n, f i) + e := by
  let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
  let E := fun i : ℕ => 34 * (((i : ℝ) + 2)^2 + 2 * (i + 2) + 3) / 2 ^ i
  change _ ≤ ∑' i, f i ∧ (∑' i, f i) ≤ _ + E n
  have step (i : ℕ) : f i + E (i + 1) ≤ E i := by
    have hp := nth_prime_le i
    dsimp [f, E]
    push_cast
    rw [pow_succ (2 : ℝ) i, ← div_div, div_right_comm, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have bound (a k : ℕ) :
      (∑ i ∈ Finset.range k, f (i + a)) + E (k + a) ≤ E a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_add]
      rw [add_assoc]
      exact (add_le_add (le_refl _) (step (k + a))).trans ih
  have blocks (a k : ℕ) : (∑ i ∈ Finset.range k, f (i + a)) ≤ E a := by
    have : 0 ≤ E (k + a) := by dsimp [E]; positivity
    linarith [bound a k]
  have nonneg (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have conv : Summable f := by
    apply summable_of_sum_range_le (c := E 0) nonneg
    simpa using blocks 0
  have split := conv.sum_add_tsum_nat_add n
  have lo : 0 ≤ ∑' i, f (i + n) := tsum_nonneg fun i => nonneg (i + n)
  have hi := Real.tsum_le_of_sum_range_le (fun i => nonneg (i + n)) (blocks n)
  constructor <;> linarith

/-- A finite interval between Farey neighbours excludes every denominator below b+d. -/
theorem farey_denominator {x : ℝ} {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hdet : b * c = a * d + 1)
    (hl : (a : ℝ) / b < x) (hr : x < (c : ℝ) / d)
    (u : ℤ) (q : ℕ) (hq : 0 < q) (hx : x = (u : ℝ) / q) : b + d ≤ q := by
  rw [hx, div_lt_div_iff₀ (by positivity) (by positivity)] at hl
  rw [hx, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  have h₁ : (a : ℤ) * q < u * b := by exact_mod_cast hl
  have h₂ : u * d < (c : ℤ) * q := by exact_mod_cast hr
  have h₃ : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have left : (1 : ℤ) ≤ u * b - a * q := by omega
  have right : (1 : ℤ) ≤ c * q - u * d := by omega
  have identity : (d : ℤ) * (u * b - a * q) + b * (c * q - u * d) = q := by
    linear_combination (q : ℤ) * h₃
  have hb' := mul_le_mul_of_nonneg_left right (show (0 : ℤ) ≤ b by positivity)
  have hd' := mul_le_mul_of_nonneg_left left (show (0 : ℤ) ≤ d by positivity)
  exact_mod_cast (show (b : ℤ) + d ≤ q by linarith)


end Prior

/-- The zero-indexed prime series used in the pinned statement. -/
def total : ℝ := ∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2^i

def primeSum (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (Nat.nth Nat.Prime i : ℝ) / 2^i

def p (m : ℕ) : ℕ := Nat.nth Nat.Prime m
def g (m : ℕ) : ℕ := p (m+1) - p m
def pre : ℕ → ℕ
  | 0 => 0
  | m+1 => 2*pre m + p m

/-- T is the weighted prime tail beginning with half the prime at rank m. -/
def T (m : ℕ) : ℝ := 2^m * (total/2) - pre m
def G (m : ℕ) : ℝ := T m - p m

theorem p_strictMono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem g_pos (m : ℕ) : 0 < g m := Nat.sub_pos_of_lt (p_strictMono (Nat.lt_succ_self _))

theorem G_succ (m : ℕ) : G (m+1) = 2*G m - (g m : ℝ) := by
  simp only [G,T,pre,g,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _)),pow_succ]
  ring

private theorem scaled_pre (m : ℕ) : (2:ℝ)^m * primeSum m = 2*(pre m:ℝ) := by
  induction m with
  | zero => simp [primeSum,pre]
  | succ m ih =>
    have step : primeSum (m+1) = primeSum m + (p m:ℝ)/2^m := by
      simp [primeSum,p,Finset.sum_range_succ]
    rw [step,pre,pow_succ]
    push_cast
    have h0 : (2:ℝ)^m ≠ 0 := by positivity
    calc
      _ = 2*((2:ℝ)^m*primeSum m) + 2*(p m:ℝ) := by field_simp
      _ = _ := by rw [ih]; ring

theorem T_eq_remainder (m : ℕ) : T m = ((2:ℝ)^m/2) * (total-primeSum m) := by
  unfold T
  linear_combination (1/2:ℝ)*scaled_pre m

private theorem series_summable : Summable (fun i : ℕ => (p i : ℝ)/2^i) := by
  apply summable_of_sum_range_le (c := total) (fun i => by positivity)
  exact fun n => (Prior.enclosure n).1

theorem T_eq_tsum (m : ℕ) : T m = ∑' j : ℕ, (p (j+m):ℝ)/2/2^j := by
  have split := series_summable.sum_add_tsum_nat_add m
  change primeSum m + (∑' i : ℕ, (p (i+m):ℝ)/2^(i+m)) = total at split
  rw [T_eq_remainder, show total-primeSum m = _ from eq_sub_of_add_eq' split |>.symm]
  rw [← tsum_mul_left]
  congr 1
  funext j
  rw [pow_add]
  field_simp

private theorem shifted_summable (m : ℕ) : Summable (fun j : ℕ => (p (j+m):ℝ)/2/2^j) := by
  have h := (summable_nat_add_iff m).2 series_summable
  have heq : (fun j:ℕ => (p (j+m):ℝ)/2/2^j) =
      (fun j:ℕ => ((2:ℝ)^m/2)*((p (j+m):ℝ)/2^(j+m))) := by
    funext j
    rw [pow_add]
    field_simp
  rw [heq]
  exact h.mul_left ((2:ℝ)^m/2)

theorem G_nonneg (m : ℕ) : 0 ≤ G m := by
  have hs : Summable (fun j : ℕ => (p m:ℝ)/2/2^j) := by
    simpa only [div_eq_mul_inv,one_mul,one_div,inv_pow] using
      summable_geometric_two.mul_left ((p m:ℝ)/2)
  have h := hs.tsum_le_tsum (g := fun j : ℕ => (p (j+m):ℝ)/2/2^j)
    (fun j => by gcongr; exact_mod_cast p_strictMono.monotone (Nat.le_add_left m j))
    (shifted_summable m)
  rw [tsum_geometric_two', ← T_eq_tsum] at h
  exact sub_nonneg.mpr h

theorem G_pos (m : ℕ) : 0 < G m := by
  have hg : 0 < (g m:ℝ) := by exact_mod_cast g_pos m
  linarith [G_succ m,G_nonneg (m+1)]

theorem G_le_poly (m : ℕ) :
    G m ≤ 17*((m:ℝ)+2)^2 + 34*((m:ℝ)+2) + 51 := by
  have h := (Prior.enclosure m).2
  change total ≤ primeSum m + 34*(((m:ℝ)+2)^2+2*(m+2)+3)/2^m at h
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^m by positivity)
  have hp : (0:ℝ) ≤ p m := by positivity
  have hcancel : (2:ℝ)^m*(34*(((m:ℝ)+2)^2+2*(m+2)+3)/2^m)
      = 34*(((m:ℝ)+2)^2+2*(m+2)+3) := by field_simp
  rw [mul_add,hcancel] at hh
  rw [G,T_eq_remainder]
  linarith only [hh,hp]


/-- With p(0)=2, the conventional one-based series has first weight 1/2. -/
def classicalTotal : ℝ := ∑' i : ℕ, (p i : ℝ) / 2^(i+1)

theorem classicalTotal_eq : classicalTotal = total / 2 := by
  unfold classicalTotal total
  rw [← tsum_div_const]
  congr 1
  funext i
  simp [p, pow_succ, div_div]

/-- Integer formed from exactly k consecutive gaps, with earlier gaps more significant. -/
def word (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * word m k + g (m+k)

theorem block_identity (m k : ℕ) : (2:ℝ)^k * G m = word m k + G (m+k) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word, show m+(k+1)=(m+k)+1 by omega, G_succ, pow_succ]
    push_cast
    linear_combination 2 * ih

theorem terminal_bound (i : ℕ) : G i ≤ (100:ℝ) * ((p i:ℝ)+8)^2 := by
  have hi : (i:ℝ) ≤ p i := by
    exact_mod_cast (show i ≤ p i from by have := Nat.add_two_le_nth_prime i; unfold p; omega)
  have hs : ((i:ℝ)+2)^2 ≤ ((p i:ℝ)+2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hp : (0:ℝ) ≤ p i := by positivity
  linarith only [G_le_poly i, mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 17),
                 mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 34),
                 sq_nonneg (p i:ℝ), hp]

theorem integer_at_rank {m e d : ℕ} (u : ℤ) (hd : 0 < d) (he : e ≤ m)
    (hx : classicalTotal = (u:ℝ) / (2^e * (d:ℝ))) :
    ∃ z : ℤ, G m = (z:ℝ) / d := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
  refine ⟨(2:ℤ)^j * u - (d:ℤ) * ((pre m:ℤ) + p m), ?_⟩
  rw [G,T,← classicalTotal_eq,hx,show (2:ℝ)^m = 2^e * 2^j by rw [hj,pow_add]]
  push_cast
  field_simp
  ring

/-- A remote block with endpoint prime Q bounds the odd denominator as soon as
the zero-indexed initial rank m has absorbed every factor 2 of the denominator. -/
theorem remote_denominator {m k e d a b c f : ℕ} (u : ℤ)
    (hd : 0 < d) (hb : 0 < b) (hf : 0 < f) (hdet : b*c=a*f+1)
    (hl : a*2^k < word m k*b)
    (hr : (word m k+100*(p (m+k)+8)^2)*f < c*2^k)
    (hx : classicalTotal = (u:ℝ)/(2^e * (d:ℝ))) :
    m < e ∨ b+f ≤ d := by
  by_cases he : e ≤ m
  · right
    obtain ⟨z,hz⟩ := integer_at_rank u hd he hx
    apply Prior.farey_denominator hb hf hdet _ _ z d hd hz
    · apply lt_of_lt_of_le (b := (word m k:ℝ)/2^k)
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hl
      · rw [div_le_iff₀ (by positivity), mul_comm (G m), block_identity]
        linarith [G_nonneg (m+k)]
    · apply lt_of_le_of_lt (b := ((word m k:ℝ)+100*((p (m+k):ℝ)+8)^2)/2^k)
      · rw [le_div_iff₀ (by positivity), mul_comm (G m), block_identity]
        linarith [terminal_bound (m+k)]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hr
  · exact Or.inl (by omega)

/-- A prime at or above 2^t has a large rank even if its exact rank is unknown. -/
theorem rank_bound {m t : ℕ} (ht : 0 < t) (hP : 2^t ≤ p m) :
    2^t ≤ t*(m+2)+1 := by
  have hcount : Nat.primeCounting (2^t) ≤ m+1 :=
    (Nat.monotone_primeCounting hP).trans_eq (Prior.pi_nth m)
  have hπ := (Chebyshev.pi_ge (2^t)).trans (show
      (Nat.primeCounting (2^t):ℝ) ≤ (m:ℝ)+1 by exact_mod_cast hcount)
  push_cast at hπ
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 0 < Real.log ((2:ℝ)^t) := by
    rw [Real.log_pow]
    exact mul_pos (by exact_mod_cast ht) htwo
  rw [div_le_iff₀ hpow, Real.log_pow] at hπ
  have hx : 1 ≤ (2:ℝ)^t := one_le_pow₀ (by norm_num)
  have hupper : Real.log ((2:ℝ)^t+1) ≤ ((t:ℝ)+1)*Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^(t+1)) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ]
        linarith
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hbound : (2:ℝ)^t ≤ (t:ℝ)*((m:ℝ)+2)+1 := by
    apply (mul_le_mul_iff_left₀ htwo).mp
    linarith only [hπ,hupper]
  exact_mod_cast hbound

#print axioms Remote251.rank_bound
#print axioms Remote251.classicalTotal_eq
#print axioms Remote251.block_identity
#print axioms Remote251.terminal_bound
#print axioms Remote251.integer_at_rank
#print axioms Remote251.remote_denominator

end Remote251
