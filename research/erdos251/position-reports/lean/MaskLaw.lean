import MaskReverse

/-!
An explicit sufficient test for exact marginal matching on the whole
support of a nonnegative weight on a finite product.
-/
noncomputable section
namespace Report251
open Finset Bridge251
variable {ι J : Type*} {T : ι → Type*} [Fintype J] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]

theorem Scheme.matching (s : Scheme ι J) (V : Submodule ℝ (Row T → ℝ))
    (base : (fun _ => (1:ℝ)) ∈ V) (fixes : ∀ f ∈ V, s.apply f = f)
    (h : Row T → ℝ) (D : Mask ι → ℝ)
    (nonneg : ∀ x, 0 ≤ h x)
    (pos : ∀ A, 0 ≤ D A) (mixing : ∀ A x, |keep A (fun y => 1-h y) x| ≤ D A)
    (small : s.loss D ≤ 1/2) (room : s.loss D * (2*s.weight) < 1) :
    ∃ v : Row T → ℝ, (∑ x, v x) = 1 ∧ Matches V (fun _ => share (Row T)) v ∧
      ∀ x, 0 ≤ v x ∧ (0 < v x ↔ 0 < h x) ∧
        |v x - share (Row T) * h x| ≤ s.loss D * (2*s.weight) * (share (Row T)*h x) := by
  let u (_ : Row T) := share (Row T)
  let w (x : Row T) := share (Row T) * h x
  have hp := share_pos (Row T)
  have hw (x : Row T) : 0 ≤ w x := mul_nonneg hp.le (nonneg x)
  have norm (f : Row T → ℝ) : cost u f = avg (fun x => |f x|) := by
    rw [cost,avg,mul_sum]
  have mix (f : Row T → ℝ) (hf : f ∈ V) :
      |evaluate u f - evaluate w f| ≤ s.loss D * cost u f := by
    have low := s.corrected (fun x => 1-h x) f (fun _ => 1) D pos mixing (by simp)
    rw [fixes f hf,fixes _ base] at low
    have eq : evaluate u f - evaluate w f =
        avg (fun x => (1-h x) * (f x * 1)) := by
      simp only [evaluation,w,u,avg,mul_sum,sub_mul,one_mul,mul_one,mul_sub,
        sum_sub_distrib,mul_assoc]
    rw [norm,eq]
    exact low
  have rev (f : Row T → ℝ) (hf : f ∈ V) :
      cost u f ≤ 2*s.weight * cost w f := by
    rw [norm]
    have exactAvg : cost w f = avg (fun x => h x * |f x|) := by
      simp only [cost,w,avg,mul_sum,mul_assoc]
    rw [exactAvg]
    exact s.reverse h f D nonneg (fixes f hf) pos mixing small
  have p : 0 ≤ s.loss D := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (pos _)
  have wpos : 0 ≤ s.weight := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨v,hv,eq,good⟩ := exact_marginal V u w mass hw base (2*s.weight) (s.loss D)
    (by positivity) p room mix rev
  refine ⟨v,hv,eq,fun x => ⟨(good x).1,?_,(good x).2.2⟩⟩
  exact (good x).2.1.trans (mul_pos_iff_of_pos_left hp)

end Report251
#print axioms Report251.Scheme.matching
