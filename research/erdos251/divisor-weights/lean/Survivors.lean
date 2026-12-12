import TransferCost

/-!
Comparison at one real argument of a complex test. Each unhit label
increases the real product. The common loss and the negative mass of
the measure are both explicit in the final bound.
-/
noncomputable section
namespace Divisor251
open Finset
variable {ι Ω R A : Type*} [Fintype ι] [Fintype Ω] [Fintype R]
variable [DecidableEq ι] [Fintype A]

theorem product_linear {J : Type*} (S : Finset J) (h : J → ℝ)
    (lo : ∀ i, 0 ≤ 1 + h i) (sign : ∀ i j, 0 ≤ h i * h j) :
    1 + ∑ i ∈ S, h i ≤ ∏ i ∈ S, (1+h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    have hn : 0 ≤ h a * ∑ i ∈ s, h i := by
      rw [Finset.mul_sum]
      exact Finset.sum_nonneg fun i _ => sign a i
    exact (show 1+(h a + ∑ i ∈ s, h i) ≤ (1+h a)*(1+∑ i ∈ s, h i) by linarith).trans
      (mul_le_mul_of_nonneg_left ih (lo a))

theorem survivor_product {J : Type*} (S : Finset J) (q e x : J → ℝ)
    (hq : ∀ i, 0 ≤ q i) (he : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    (hx : ∀ i, 1 + q i - e i ≤ x i) :
    (1 - ∑ i ∈ S, e i)*(1 + ∑ i ∈ S, q i) ≤ ∏ i ∈ S, x i := by
  have E : 1 - ∑ i ∈ S, e i ≤ ∏ i ∈ S, (1-e i) := by
    simpa [sub_eq_add_neg] using product_linear S (fun i => -e i)
      (fun i => by linarith [he1 i])
      (fun i j => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (he i)) (neg_nonpos.mpr (he j)))
  have Q := product_linear S q (fun i => add_nonneg zero_le_one (hq i))
    (fun i j => mul_nonneg (hq i) (hq j))
  refine (mul_le_mul E Q (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hq i))
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (he1 i))).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (he1 i)) (add_nonneg zero_le_one (hq i)))
    (fun i _ => by nlinarith [hx i, mul_nonneg (he i) (hq i)])

def deficit (w : A → ℝ) : ℝ := ∑ x, max (-(w x)) 0

theorem variation (w : A → ℝ) (mass : ∑ x, w x = 1) :
    ∑ x, |w x| = 1 + 2 * deficit w := by
  rw [deficit,← mass,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases le_total (w x) 0 with h | h
  · rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem signed_lower (w g z : A → ℝ) (mass : ∑ x, w x = 1)
    {p a C : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hg : ∀ x, 0 ≤ g x) (lower : ∀ x, p*(1+a*g x) ≤ z x) (upper : ∀ x, z x ≤ C) :
    p*(1+a*∑ x, w x * g x) ≤ ∑ x, w x*z x + deficit w*C := by
  have step (x : A) : p*(w x+a*(w x*g x)) ≤ w x*z x + max (-w x) 0*C := by
    rcases le_total (w x) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h)]
      have lhs : p*(w x+a*(w x*g x)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp
        (add_nonpos h (mul_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonpos_of_nonneg h (hg x))))
      exact lhs.trans (by nlinarith [mul_le_mul_of_nonpos_left (upper x) h])
    · rw [max_eq_right (neg_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_left (lower x) h]
  have v := Finset.sum_le_sum (s := Finset.univ) fun x _ => step x
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,mass] at v
  exact v

theorem survivor_bound (w : (ι → Ω) → ℝ) (H : ι → Ω → ℂ → ℂ)
    (c : R → ℝ) (v : R → ι → Ω → ℝ) (cost : R → ι → ℝ)
    (hw : ∀ x, w x = ∑ r, c r * ∏ i, v r i (x i))
    {b : ℝ} (hb : 0 ≤ b) (total : ∀ r, ∑ i, cost r i ≤ b)
    (parts : ∀ r i, Growth (localSum (v r i) (H i)) (cost r i))
    (bound : ∀ i y t, ‖H i y ((t : ℝ) * Complex.I)‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (mass : ∑ x, w x = 1) (g : (ι → Ω) → ℝ)
    {p a C : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hg : ∀ x, 0 ≤ g x)
    (lower : ∀ x, p*(1+a*g x) ≤ (∏ i, H i (x i) s).re)
    (upper : ∀ x : ι → Ω, (∏ i, H i (x i) s).re ≤ C) :
    p*(1+a*∑ x, w x * g x) ≤
      (1+2*deficit w)*Real.exp (b*s) + deficit w*C := by
  have up := signed_column_test w H c v cost hw hb total parts bound hs
  rw [variation w mass] at up
  simp only [transform, Complex.re_sum, Complex.re_ofReal_mul] at up
  exact (signed_lower w g _ mass hp ha hg lower upper).trans (add_le_add up le_rfl)

end Divisor251

#print axioms Divisor251.product_linear
#print axioms Divisor251.survivor_product
#print axioms Divisor251.variation
#print axioms Divisor251.signed_lower
#print axioms Divisor251.survivor_bound
