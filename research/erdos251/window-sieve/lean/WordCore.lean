import Hybrid

/-!
Removing a single square controls the fractional part of a prime-gap tail.
The conclusions below are conditional only on the indicated finite prime positions.
The analytic assertion that the positions occur remains open.
-/
noncomputable section
namespace WordCore251
open Remote251 Hybrid251

def siteWithout (u i : ℕ) : ℕ :=
  if i < u then 2*i^2 else 2*(i+1)^2

def costWithout (u i : ℕ) : ℝ :=
  if i < u then 4*i+6+(4*(u:ℝ)+6)/2^(u-i) else 4*(i:ℝ)+10

theorem cost_step (u i : ℕ) :
    costWithout u (i+1) =
      2*costWithout u i - ((siteWithout u (i+1):ℝ) - siteWithout u i) := by
  by_cases h : i+1 < u
  · have hi : i < u := by omega
    simp only [costWithout,siteWithout,if_pos h,if_pos hi]
    rw [show u-i=u-(i+1)+1 by omega, pow_succ]
    push_cast
    field_simp
    ring
  by_cases hi : i < u
  · have he : u=i+1 := by omega
    simp only [costWithout,siteWithout,if_neg h,if_pos hi,show u-i=1 by omega]
    rw [he]
    push_cast
    ring
  simp only [costWithout,siteWithout,if_neg h,if_neg hi]
  push_cast
  ring

def Exact (n D u m : ℕ) : Prop :=
  ∀ i ≤ m, p (n+i) = p n + D * siteWithout u i

theorem core (n D u m : ℕ) (hm : Exact n D u m) :
    (2:ℝ)^m * (G n - (D:ℝ)*costWithout u 0) = G (n+m) - (D:ℝ)*costWithout u m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => hm i (by omega))
    have step : (g (n+m):ℝ) =
        (D:ℝ)*((siteWithout u (m+1):ℝ)-siteWithout u m) := by
      unfold g
      rw [Nat.cast_sub (p_strictMono.monotone (Nat.le_succ _)), show (n+m).succ=n+(m+1) by omega,
          hm (m+1) le_rfl, hm m (by omega)]
      push_cast
      ring
    rw [← Nat.add_assoc n m, G_succ (n+m), cost_step, step, pow_succ]
    linear_combination 2*prev

/-- A nonnegative error computable from a finite list of prime ranks. -/
def error (n D m t : ℕ) (b : ℕ → ℕ) : ℝ :=
  (charge (n+m) t b + D*(4*(m:ℝ)+10))/2^m

theorem close (n D u m t : ℕ) (b : ℕ → ℕ) (hu : u ≤ m)
    (hm : Exact n D u m) (h0 : b 0 = 0) (mono : Monotone b) :
    |G n - D*costWithout u 0| ≤ error n D m t b := by
  have a := charge_bound (n+m) t b h0 mono
  have ap := G_pos (n+m)
  have dp : 0 ≤ (D:ℝ)*(4*m+10) := by positivity
  unfold error
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (show (0:ℝ)<2^m by positivity),
      ← abs_mul,core n D u m hm,costWithout,if_neg (not_lt.mpr hu)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict dyadic cylinder. A positive width r and a code below 2^r specify
the first r binary digits of the fractional part of 2^n times the series. -/
def Inside (n r code : ℕ) : Prop :=
  ∃ z : ℤ, (code:ℝ) < 2^r*(2^n*classicalTotal-(z:ℝ)) ∧
    (2:ℝ)^r*(2^n*classicalTotal-(z:ℝ)) < (code:ℝ)+1

theorem midpoint (D r c : ℕ)
    (hcode : D*(2*(r+2)+3) ≡ 2*c+1 [MOD 2^(r+1)]) :
    ∃ z : ℤ, (2:ℝ)^(r+1)*(D*costWithout (r+2) 0-z)=2*c+1 := by
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp hcode
  have eq : (2*(c:ℝ)+1) - D*(2*((r:ℝ)+2)+3) = 2^(r+1)*(v:ℝ) := by
    have h := congrArg (fun t : ℤ => (t:ℝ)) hv
    push_cast at h
    exact h
  refine ⟨6*(D:ℤ)-v,?_⟩
  rw [costWithout, if_pos (by omega),Nat.sub_zero]
  push_cast
  rw [show (2:ℝ)^(r+2)=2^(r+1)*2 by ring]
  field_simp
  linarith only [eq]

theorem finite_word (n D m r c t : ℕ) (b : ℕ → ℕ)
    (hu : r+2 ≤ m) (hm : Exact n D (r+2) m)
    (h0 : b 0 = 0) (mono : Monotone b)
    (hcode : D*(2*(r+2)+3) ≡ 2*c+1 [MOD 2^(r+1)])
    (herr : (2:ℝ)^(r+1)*error n D m t b < 1) : Inside n r c := by
  obtain ⟨z,hz⟩ := midpoint D r c hcode
  have est := (mul_le_mul_of_nonneg_left (close n D (r+2) m t b hu hm h0 mono)
    (show (0:ℝ) ≤ 2^(r+1) by positivity)).trans_lt herr
  rw [← abs_of_pos (show (0:ℝ)<2^(r+1) by positivity),← abs_mul,abs_lt] at est
  refine ⟨z + (pre n:ℤ) + (p n:ℤ),?_⟩
  have shift : (2:ℝ)^n*classicalTotal - (((z + (pre n:ℤ) + (p n:ℤ)):ℤ):ℝ) = G n - z := by
    rw [classicalTotal_eq,G,T]
    push_cast
    ring
  rw [shift]
  rw [pow_succ] at hz est
  constructor <;> linarith only [hz,est.1,est.2]

/-- Words beginning with arbitrarily many zeroes, strictly away from
the exact left endpoint, suffice to rule out any rational value. -/
theorem pinned_of_zero (h : ∀ M : ℕ, ∃ n r : ℕ, M ≤ r ∧ Inside n r 0) :
    type_of% @Erdos251.erdos_251 := by
  have irr : Irrational classicalTotal := by
    by_contra rat
    obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
    obtain ⟨n,r,big,z,lo,hi⟩ := h x.den
    let a : ℤ := 2^n*x.num-z*x.den
    have d : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
    have q : (x.den:ℝ)*(2^n*classicalTotal-z)=(a:ℝ) := by
      rw [hx,Rat.cast_def]
      unfold a
      push_cast
      field_simp
    have small : (2:ℝ)^r*(a:ℝ) < x.den := by
      rw [← q]
      norm_num at hi
      linarith only [mul_lt_mul_of_pos_left hi d]
    have pos : (0:ℝ) < (a:ℝ) := by
      rw [← q]
      norm_num at lo
      exact mul_pos d (sub_pos.mpr lo)
    have larg : (1:ℝ) ≤ (a:ℝ) := by
      have ap : (0:ℤ) < a := by exact_mod_cast pos
      exact_mod_cast (show (1:ℤ) ≤ a by omega)
    have e : (x.den:ℝ) ≤ 2^r := by exact_mod_cast (big.trans Nat.lt_two_pow_self.le)
    exact (not_lt_of_ge (e.trans (le_mul_of_one_le_right (by positivity) larg))) small
  change Irrational total
  rw [classicalTotal_eq] at irr
  exact Irrational.of_div_ratCast (q := (2:ℚ)) (by exact_mod_cast irr)

#print axioms WordCore251.core
#print axioms WordCore251.midpoint
#print axioms WordCore251.finite_word
#print axioms WordCore251.pinned_of_zero
end WordCore251
