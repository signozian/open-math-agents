import ExtrapolationCost

/-!
Uniform product matching with an explicit support and relative error.
Tensor tests include all joint indicators on the inspected letters.
-/
noncomputable section
namespace Report251
open Finset Bridge251
variable {ι J Γ : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype Γ]
    [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

def Exact (T : ι → Type*) [∀ i, Fintype (T i)] (q : ℕ) (w : Row T → ℝ) :=
  ∀ (f : (i : ι) → T i → ℝ) (B : Finset ι), B.card ≤ q →
    (∀ i, i ∉ B → ∀ z, f i z = 1) →
      (∑ x, w x * tensor f x) = avg (tensor f)

theorem product_correction (q : ℕ) (v : J → ℝ) (hv : Function.Injective v)
    (half : ∀ j, v j ∈ Set.Icc (0:ℝ) (1/2)) (nodes : q < Fintype.card J)
    (c : Γ → ℂ) (ξ : Γ → (i : ι) → T i → ℂ)
    (unit : ∀ u i y, ‖ξ u i y‖ = 1)
    (h : Row T → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (modes : ∀ x, 1-h x = ∑ u, (c u * ∏ i, ξ u i (x i)).re)
    (small : price v ^ 2 * penalty c (moduli ξ) ≤ 1/2)
    (room : price v ^ 2 * penalty c (moduli ξ) * (2*price v) < 1) :
    ∃ w : Row T → ℝ, (∑ x, w x) = 1 ∧ Exact T q w ∧
      ∀ x, 0 ≤ w x ∧ (0 < w x ↔ 0 < h x) ∧
        |w x - share (Row T) * h x| ≤
          price v ^ 2 * penalty c (moduli ξ) * (2*price v) * (share (Row T)*h x) := by
  let s := interpolateMasks ι v
  let D := expense c (moduli ξ)
  have hd (u : Γ) (i : ι) : moduli ξ u i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,norm_expectC (unit u i)⟩
  have p : 0 ≤ price v := sum_nonneg fun _ _ => abs_nonneg _
  have cost : s.loss D ≤ price v ^ 2 * penalty c (moduli ξ) := mask_loss v half c _ hd
  have cost' : s.loss D * (2*s.weight) ≤ price v ^ 2 * penalty c (moduli ξ) * (2*price v) := by
    rw [show s.weight = price v from mask_price v half]
    exact mul_le_mul_of_nonneg_right cost (by positivity)
  obtain ⟨w,hw,eq,ok⟩ := s.matching (s.fixedSpace T) (recovers_one v hv)
    (fun _ hmem => hmem) h D nonneg (expense_pos c _ (fun u i => (hd u i).1))
    (mode_bound c ξ unit h modes) (cost.trans small) (cost'.trans_lt room)
  refine ⟨w,hw,?_,fun x => ⟨(ok x).1,(ok x).2.1,?_⟩⟩
  · intro f B hs fixed
    have he := point_recovery v hv f B (hs.trans_lt nodes) fixed
    have e := (eq (tensor f) he).symm
    simpa only [evaluation,avg,mul_sum] using e
  · exact (ok x).2.2.trans (mul_le_mul_of_nonneg_right cost'
      (mul_nonneg (share_pos _).le (nonneg x)))

end Report251
#print axioms Report251.product_correction
