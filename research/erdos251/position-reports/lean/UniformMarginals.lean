import ProductCorrection
import NodePrice

/-!
A dimension-free sufficient condition with a numerical constant. Each
joint specification on at most q letters has exactly its original
probability under the new law.
-/
noncomputable section
namespace Report251
open Finset
variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ]
    {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

omit [∀ i, Nonempty (T i)] in
theorem Exact.cylinder [∀ i, DecidableEq (T i)] {q : ℕ} {w : Row T → ℝ}
    (ok : Exact T q w) (B : Finset ι) (n : B.card ≤ q) (y : Row T) :
    (∑ x : Row T with ∀ i ∈ B, x i = y i, w x) =
      ∑ x : Row T with ∀ i ∈ B, x i = y i, share (Row T) := by
  let f (i : ι) (z : T i) : ℝ := if i ∈ B → z = y i then 1 else 0
  have inactive (i : ι) (hi : i ∉ B) (z : T i) : f i z = 1 := by simp [f,hi]
  have e (x : Row T) : tensor f x = if ∀ i ∈ B, x i = y i then 1 else 0 := by
    simp only [tensor,f,prod_boole,mem_univ,true_implies]
  have h := ok f B n inactive
  simpa only [avg,mul_sum,e,mul_ite,mul_one,mul_zero,sum_filter] using h

def bound (q : ℕ) (c : Γ → ℂ) (d : Γ → ι → ℝ) :=
  2*(6:ℝ)^(3*q) * penalty c d

theorem uniform_marginals (q : ℕ) (hq : 0 < q)
    (c : Γ → ℂ) (ξ : Γ → (i : ι) → T i → ℂ)
    (unit : ∀ u i y, ‖ξ u i y‖ = 1)
    (h : Row T → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (modes : ∀ x, 1-h x = ∑ u, (c u * ∏ i, ξ u i (x i)).re)
    (small : bound q c (moduli ξ) < 1) :
    ∃ w : Row T → ℝ, (∑ x, w x) = 1 ∧ Exact T q w ∧
      ∀ x, 0 ≤ w x ∧ (0 < w x ↔ 0 < h x) ∧
        |w x - share (Row T) * h x| ≤ bound q c (moduli ξ) * (share (Row T)*h x) := by
  let v := nodes q
  let E := penalty c (moduli ξ)
  have nn : 0 ≤ E := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have nc : 0 ≤ price v := sum_nonneg fun _ _ => abs_nonneg _
  have h6 : price v ≤ 6^q := price_bound hq
  have t : 2 * (6:ℝ)^(3*q) * E = bound q c (moduli ξ) := rfl
  have cost : price v ^ 2 * E * (2*price v) ≤ bound q c (moduli ξ) := by
    rw [← t,Nat.mul_comm 3,pow_mul]
    calc
      _ ≤ (6^q)^2 * E * (2*6^q) := by gcongr
      _ = _ := by ring
  have low : price v ^ 2 * E ≤ 1/2 := by
    have k : price v ^ 2 * E * 2 ≤ bound q c (moduli ξ) := by
      rw [← t,Nat.mul_comm 3,pow_mul]
      calc
        _ ≤ (6^q)^2 * E * 2 := by gcongr
        _ ≤ _ := by
          have z := mul_le_mul_of_nonneg_left
            (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n := q))
            (by positivity : 0 ≤ (6^q)^2 * E)
          linarith only [z]
    linarith
  obtain ⟨w,hw,eq,good⟩ := product_correction q v (nodes_anti hq).injective
    (nodes_half q) (by simp) c ξ unit h nonneg modes low (cost.trans_lt small)
  refine ⟨w,hw,eq,fun x => ⟨(good x).1,(good x).2.1,?_⟩⟩
  exact (good x).2.2.trans (mul_le_mul_of_nonneg_right cost
    (mul_nonneg (share_pos _).le (nonneg x)))

end Report251
#print axioms Report251.Exact.cylinder
#print axioms Report251.uniform_marginals
