import Response

/-!
For the explicit factorial schedule, the normalized signed score has
eventual lower bound -epsilon for EVERY positive epsilon. Rationality
would make the score eventually nonpositive, hence force convergence to zero.
-/
noncomputable section
namespace Boundary251
open Remote251 Response251 Filter Topology

/-- Largest factorial with square at most the bit length of j. -/
def cutoff (j : ℕ) := Nat.findGreatest (fun t => t.factorial^2 ≤ j.log2+1) (j.log2+1)
def multiplier (j : ℕ) := (cutoff j).factorial
def score (j : ℕ) : ℝ := totalExcess j (multiplier j)/(2:ℝ)^j

theorem positive (j : ℕ) : 0 < multiplier j := Nat.factorial_pos _

theorem squared (j : ℕ) : multiplier j ^ 2 ≤ j.log2+1 :=
  Nat.findGreatest_spec (P := fun t => t.factorial^2 ≤ j.log2+1)
    (Nat.zero_le (j.log2+1)) (by simp)

theorem eventually_divides (m : ℕ) (hm : 0 < m) :
    ∃ j₀, ∀ j ≥ j₀, m ∣ multiplier j := by
  refine ⟨2^(m.factorial^2+m),?_⟩
  intro j hj
  have lj := (Nat.le_log2 (show j≠0 by exact (lt_of_lt_of_le (by positivity) hj).ne')).mpr hj
  apply Nat.dvd_factorial hm
  exact Nat.le_findGreatest (P := fun t => t.factorial^2 ≤ j.log2+1) (by omega) (by omega)

theorem wide (j : ℕ) : 2*(j*multiplier j^2) < 2 ^ width j := by
  have h1 := Nat.lt_log2_self (n := j)
  have h2 := Nat.lt_log2_self (n := j.log2+1)
  have h3 := Nat.mul_lt_mul_of_lt_of_le h1 h2.le (by positivity)
  rw [← pow_add] at h3
  have h4 := Nat.mul_le_mul_left j (squared j)
  have eq : width j = (j.log2 + 1 + ((j.log2+1).log2+1)) + 2 := by
    unfold width
    omega
  rw [eq,pow_add (2:ℕ) _ 2]
  omega

theorem band_prime (j : ℕ) (hj : 8 ≤ j) :
    (budget j:ℝ) ≤ 30 * (2:ℝ)^j * j := by
  let N := (2:ℕ)^j
  let q := p (4*N)
  have np : 0 < N := by unfold N; positivity
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from np)
  have qp : (2:ℝ) ≤ q := by
    have := Nat.add_two_le_nth_prime (4*N)
    change _ ≤ p (4*N) at this
    exact_mod_cast (show 2 ≤ q by unfold q; omega)
  have logq : 0 < Real.log (q:ℝ) := Real.log_pos (by linarith)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cheb := Chebyshev.pi_ge q
  rw [show Nat.primeCounting q = 4*N+1 from Prior.pi_nth _, div_le_iff₀ logq] at cheb
  push_cast at cheb
  have size := Prior.nth_prime_le (4*N)
  change (q:ℝ) ≤ _ at size
  push_cast at size
  have logmax : Real.log ((q:ℝ)+1) ≤ (2*(j:ℝ)+10)*Real.log 2 := by
    have large : (q:ℝ)+1 ≤ (2:ℝ)^(2*j+10) := by
      rw [pow_add,mul_comm (2:ℕ) j,pow_mul,show (2:ℝ)^j = N by simp [N]]
      norm_num
      nlinarith [sq_nonneg ((N:ℝ)-1)]
    have r := Real.log_le_log (by positivity : 0 < (q:ℝ)+1) large
    rw [Real.log_pow] at r
    push_cast at r
    exact r
  have lq := (Real.log_le_log (by linarith : 0 < (q:ℝ)) (by linarith : (q:ℝ) ≤ q+1)).trans logmax
  have est : (q:ℝ) ≤ (4*(N:ℝ)+2)*(2*(j:ℝ)+10) := by
    apply (mul_le_mul_iff_left₀ log2).mp
    have r := mul_le_mul_of_nonneg_left lq (by positivity : 0 ≤ 4*(N:ℝ)+1)
    linarith only [cheb,logmax,r]
  have nj : (8:ℝ) ≤ j := by exact_mod_cast hj
  have upper : (q:ℝ) ≤ 6*(N:ℝ)*(4*(j:ℝ)) :=
    est.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have b : budget j ≤ q+1 := Nat.add_le_add_right (Nat.sub_le _ _) 1
  have br : (budget j:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast b
  rw [show (2:ℝ)^j = N by simp [N]]
  nlinarith [mul_le_mul one nj (by norm_num) (by positivity)]

theorem room (u j : ℕ) (hj : 0 < j)
    (huge : 2^(u*u*u)*u ≤ multiplier j) :
    (2:ℝ)^(u*u*u)*u < (2:ℝ)^(width j)/(multiplier j*j) := by
  have pos := positive j
  apply (lt_div_iff₀ (by positivity)).mpr
  have h : 2^(u*u*u)*u*(multiplier j*j) < 2^width j := by
    have low := Nat.mul_le_mul_right (multiplier j*j) huge
    have id : multiplier j*(multiplier j*j) = j*multiplier j^2 := by ring
    rw [id] at low
    have big := wide j
    omega
  exact_mod_cast h

theorem finite_boundary (u j : ℕ) (hj : 8 ≤ j) (hu : 0 < u)
    (big : u*u*u ≤ j) (huge : 2^(u*u*u)*u ≤ multiplier j) :
    -(63:ℝ)/u ≤ score j := by
  have up : (0:ℝ) < u := by positivity
  have step : (u:ℝ) < 2^(u*u)*(1/u:ℝ) := by
    rw [← mul_div_assoc,mul_one,lt_div_iff₀ up]
    exact_mod_cast (Nat.lt_two_pow_self (n := u*u))
  have hr := room u j (by omega) huge
  have ff := unconditional_lower j (multiplier j) (u*u) u (1/u) u hj (positive j)
    (by positivity) up step hr
  let N := (2:ℕ)^j
  let Q := (2:ℕ)^width j
  have hp : (0:ℝ) < j := by positivity
  have np : (0:ℝ) < N := by unfold N; positivity
  have qp : (0:ℝ) < Q := by unfold Q; positivity
  have huN : u*u*u ≤ N := big.trans (Nat.lt_two_pow_self (n := j)).le
  have huQ : u ≤ Q := by
    have hd := positive j
    have h1 := Nat.le_mul_of_pos_left u (by positivity : 0 < (2:ℕ)^(u*u*u))
    have h2 := Nat.le_mul_of_pos_left (multiplier j) (show 0 < multiplier j*j by positivity)
    have h3 := wide j
    rw [show multiplier j*j*multiplier j = j*multiplier j^2 by ring] at h2
    unfold Q
    omega
  have B : (budget j:ℝ) ≤ 30*N*j := by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using band_prime j hj
  have m1 : (budget j:ℝ)/(j*u) ≤ 30*N/u := by
    rw [div_le_div_iff₀ (by positivity) up]
    linear_combination (u:ℝ)*B
  have m2 : (budget j:ℝ)/(Q*j) ≤ 30*N/u := by
    rw [div_le_div_iff₀ (by positivity) up]
    have h := mul_le_mul_of_nonneg_left (show (u:ℝ) ≤ Q by exact_mod_cast huQ)
      (by positivity : (0:ℝ) ≤ 30*N*j)
    linarith only [mul_le_mul_of_nonneg_right B up.le,h]
  have c1 : ((N+u*u*u:ℕ):ℝ)/(u+1) ≤ 2*N/u := by
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) up
      (show (u:ℝ) ≤ u+1 by linarith)).trans
    apply div_le_div_of_nonneg_right _ up.le
    exact_mod_cast (show N+u*u*u ≤ 2*N by omega)
  have summ : -((N:ℝ)*(1/u) + (budget j:ℝ)/(j*u) + ((N+u*u*u:ℕ):ℝ)/(u+1) +
      (budget j:ℝ)/(Q*j)) ≤ totalExcess j (multiplier j) := by
    simpa only [N,Q,Nat.cast_pow,Nat.cast_ofNat] using ff
  unfold score
  rw [show (2:ℝ)^j = N by simp [N],le_div_iff₀ np]
  have combine : -((N:ℝ)*(1/u)+30*N/u+2*N/u+30*N/u) = -63/u*N := by ring
  linarith only [combine,m1,m2,c1,summ]

theorem lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, -ε < score j := by
  obtain ⟨u,hu⟩ := exists_nat_gt (63/ε)
  have hpos : (0:ℝ) < u := lt_trans (by positivity) hu
  have up : 0 < u := by exact_mod_cast hpos
  have hsmall : (63:ℝ)/u < ε := by
    rw [div_lt_iff₀ hε] at hu
    rw [div_lt_iff₀ hpos,mul_comm ε]
    exact hu
  obtain ⟨j₀,hj⟩ := eventually_divides (2^(u*u*u)*u) (by positivity)
  apply eventually_atTop.2
  refine ⟨max 8 (max j₀ (u*u*u)),?_⟩
  intro j hj'
  have bound := finite_boundary u j (by omega) up (by omega)
    (Nat.le_of_dvd (positive j) (hj j (by omega)))
  rw [neg_div] at bound
  exact (neg_lt_neg hsmall).trans_le bound

theorem pinned (often : ∀ s : ℕ, ∃ j ≥ s, 0 < score j) :
    type_of% @Erdos251.erdos_251 := by
  apply pinned_schedule multiplier positive eventually_divides
  intro s
  obtain ⟨j,hj,h⟩ := often s
  unfold score at h
  rw [lt_div_iff₀ (by positivity),zero_mul] at h
  exact ⟨j,hj,h⟩

theorem nonpositive_of_failure (h : ¬ (type_of% @Erdos251.erdos_251)) :
    ∀ᶠ j in atTop, score j ≤ 0 := by
  have no : ¬ ∀ s : ℕ, ∃ j ≥ s, 0 < score j := fun good => h (pinned good)
  push Not at no
  exact eventually_atTop.2 no

theorem zero_of_failure (h : ¬ (type_of% @Erdos251.erdos_251)) :
    Tendsto score atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [lower ε hε,nonpositive_of_failure h] with j hj hj'
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨hj,hj'.trans_lt hε⟩

#print axioms Boundary251.finite_boundary
#print axioms Boundary251.lower
#print axioms Boundary251.pinned
#print axioms Boundary251.zero_of_failure

#print axioms Boundary251.squared
#print axioms Boundary251.eventually_divides
#print axioms Boundary251.wide
#print axioms Boundary251.band_prime
end Boundary251
