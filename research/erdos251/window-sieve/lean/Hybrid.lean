import Remote

/-!
A finite criterion for Erdős 251 using an odd dilation of the quadratic
pattern with one extra position. All counts concern the genuine primes.
The analytic existence of the configurations is a separate input.
-/

noncomputable section
namespace Hybrid251
open Remote251 Finset

/-- 0, 2, 8, 14, 18, 32, 50, ... -/
def site (i : ℕ) : ℕ :=
  if i < 3 then 2*i^2 else if i = 3 then 14 else 2*(i-1)^2

/-- Weighted gap cost of the infinite model starting at site i. -/
def cost (i : ℕ) : ℝ :=
  if i = 0 then 37/8 else if i = 1 then 29/4 else if i = 2 then 17/2
  else if i = 3 then 11 else 4*(i:ℝ)+2

theorem cost_step (i : ℕ) :
    cost (i+1) = 2*cost i - ((site (i+1):ℝ) - site i) := by
  by_cases small : i < 4
  · interval_cases i <;> norm_num [cost,site]
  have hi : 4 ≤ i := by omega
  simp only [cost,site, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1),
    if_neg (by omega : i ≠ 2), if_neg (by omega : i ≠ 3),
    if_neg (by omega : ¬ i < 3), if_neg (by omega : i+1 ≠ 0),
    if_neg (by omega : i+1 ≠ 1), if_neg (by omega : i+1 ≠ 2),
    if_neg (by omega : i+1 ≠ 3), if_neg (by omega : ¬ i+1 < 3),
    Nat.add_sub_cancel]
  push_cast [Nat.cast_sub (by omega : 1 ≤ i)]
  ring

/-- The measured initial ranks have the required spacings. -/
def HasCore (n D r : ℕ) : Prop :=
  ∀ i ≤ r, p (n+i) = p n + D * site i

theorem core_identity (n D r : ℕ) (hm : HasCore n D r) :
    (2:ℝ)^r * (G n - 37*(D:ℝ)/8) = G (n+r) - (D:ℝ)*cost r := by
  induction r with
  | zero => norm_num [cost]; ring
  | succ r ih =>
    have prev := ih (fun i hi => hm i (by omega))
    have step : (g (n+r):ℝ) = (D:ℝ)*((site (r+1):ℝ)-site r) := by
      unfold g
      rw [Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _)), show (n+r).succ = n+(r+1) by omega,
          hm (r+1) le_rfl, hm r (by omega)]
      push_cast
      ring
    rw [← Nat.add_assoc n r, G_succ (n+r), cost_step, step, pow_succ]
    linear_combination 2*prev

/-- A rank segment can be charged at its first weight. -/
theorem one_span (n r : ℕ) :
    G n ≤ ((p (n+r):ℝ) - p n)/2 + G (n+r)/2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg : (g (n+r):ℝ) = (p (n+r+1):ℝ) - p (n+r) := by
      rw [g, Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _))]
    have hcut : (g (n+r):ℝ) / (2:ℝ)^(r+1) ≤ g (n+r) / (2:ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
    rw [← Nat.add_assoc n r, G_succ, sub_div (2*G (n+r)), pow_succ]
    have twice : 2*G (n+r)/(2^r*2) = G (n+r)/2^r := by ring
    rw [twice]
    rw [pow_succ] at hcut
    linarith only [ih,hg,hcut]

/-- b records lower rank counts at successively wider physical intervals. -/
def charge (v t : ℕ) (b : ℕ → ℕ) : ℝ :=
  (∑ i ∈ range t, ((p (v+b (i+1)):ℝ) - p v) / 2^(b i + 1)) +
  100*((p (v+b t):ℝ)+8)^2 / 2^(b t)

theorem charge_bound (v t : ℕ) (b : ℕ → ℕ) (h0 : b 0 = 0) (mono : Monotone b) :
    G v ≤ charge v t b := by
  have advance (u : ℕ) :
      G v ≤ (∑ i ∈ range u, ((p (v+b (i+1)):ℝ)-p v) / 2^(b i+1)) +
        G (v+b u)/2^(b u) := by
    induction u with
    | zero => simp [h0]
    | succ u ih =>
      let r := b (u+1)-b u
      have hr : b u+r=b (u+1) := by
        dsimp [r]
        exact Nat.add_sub_of_le (mono (Nat.le_succ u))
      have one := one_span (v+b u) r
      rw [Nat.add_assoc,hr] at one
      have hp : (p v:ℝ) ≤ p (v+b u) := by
        exact_mod_cast p_strictMono.monotone (Nat.le_add_right v (b u))
      have span : G (v+b u) ≤ ((p (v+b (u+1)):ℝ)-p v)/2 + G (v+b (u+1))/2^r :=
        by linarith
      have scaled := div_le_div_of_nonneg_right span (show (0:ℝ) ≤ 2^(b u) by positivity)
      rw [add_div,div_div,div_div,mul_comm (2:ℝ) (2^(b u)), ←pow_succ,
          mul_comm ((2:ℝ)^r) (2^(b u)),←pow_add,hr] at scaled
      rw [sum_range_succ,add_assoc]
      exact ih.trans (by gcongr)
  exact (advance t).trans
    (add_le_add_right (div_le_div_of_nonneg_right (terminal_bound _) (by positivity)) _)

def smallError (n D r t : ℕ) (b : ℕ → ℕ) : ℝ :=
  (charge (n+r) t b + D*cost r)/2^r

theorem error_bound (n D r t : ℕ) (b : ℕ → ℕ) (hm : HasCore n D r)
    (h0 : b 0 = 0) (mono : Monotone b) :
    |G n - 37*D/8| ≤ smallError n D r t b := by
  have a := charge_bound (n+r) t b h0 mono
  have ap := G_pos (n+r)
  have cp : 0 ≤ cost r := by unfold cost; split_ifs <;> positivity
  have dp := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) cp
  unfold smallError
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (show (0:ℝ)<2^r by positivity),
      ← abs_mul,core_identity n D r hm]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The hypothesis involves only finite windows. D can vary with the window. -/
def Windows : Prop := ∀ N C : ℕ, 0 < C →
  ∃ n D r t : ℕ, ∃ b : ℕ → ℕ, N ≤ n ∧ Odd D ∧ HasCore n D r ∧
    b 0 = 0 ∧ Monotone b ∧ (C:ℝ)*smallError n D r t b < 1

theorem lattice_separation (z : ℤ) (d D : ℕ) (hd : Odd d) (hD : Odd D) :
    1 ≤ |8*(z:ℝ) - 37*(D:ℝ)*d| := by
  have odd : Odd (37*(D:ℤ)*d) := by
    exact_mod_cast ((show Odd (37:ℕ) by decide).mul hD).mul hd
  obtain ⟨w, hw⟩ := odd
  have ne : 8*z - 37*(D:ℤ)*d ≠ 0 := by omega
  have hz : (0:ℤ) < |8*z - 37*(D:ℤ)*d| := abs_pos.mpr ne
  exact_mod_cast (show (1:ℤ) ≤ |8*z - 37*(D:ℤ)*d| by omega)

/-- Odd dilations allow the entire pattern to vary at every scale. -/
theorem irrational_classical (windows : Windows) : Irrational classicalTotal := by
  by_contra rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  obtain ⟨e,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd x.den_nz
  have dp : 0 < d := by obtain ⟨u,hu⟩ := hd; omega
  have eq : classicalTotal = (x.num:ℝ)/(2^e*(d:ℝ)) := by
    rw [hx,Rat.cast_def,he]
    push_cast
    rfl
  obtain ⟨n,D,r,t,b,hn,hD,hm,h0,hmono,herr⟩ := windows e (8*d) (by omega)
  obtain ⟨z,hz⟩ := integer_at_rank x.num dp hn eq
  have scaled := mul_le_mul_of_nonneg_left (error_bound n D r t b hm h0 hmono)
    (show (0:ℝ) ≤ ((8*d:ℕ):ℝ) by positivity)
  have close := scaled.trans_lt herr
  have eqabs : ((8*d:ℕ):ℝ)*|G n-37*D/8| = |8*(z:ℝ)-37*D*d| := by
    rw [← abs_of_pos (by positivity : (0:ℝ) < ((8*d:ℕ):ℝ)), ← abs_mul,hz]
    congr 1
    push_cast
    field_simp
  rw [eqabs] at close
  exact (not_lt_of_ge (lattice_separation z d D hd hD)) close

theorem pinned (windows : Windows) : type_of% @Erdos251.erdos_251 := by
  change Irrational total
  have h := irrational_classical windows
  rw [classicalTotal_eq] at h
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast h)

#print axioms Hybrid251.core_identity
#print axioms Hybrid251.charge_bound
#print axioms Hybrid251.error_bound
#print axioms Hybrid251.lattice_separation
#print axioms Hybrid251.pinned
end Hybrid251
