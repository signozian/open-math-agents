import TenGroups
import SignedSpread
import LayoutCriterion

/-!
Put the two signed continuation sums on the same row as the two early
groups. The exceptional cost can bound discarded sites as well as rows.
-/
noncomputable section
namespace Semi251
open Finset
variable {Ω : Type*} [Fintype Ω]

structure Sample (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  z : Ω → ℕ → ℝ
  u : Ω → ℝ
  v : Ω → ℝ
  loss : Ω → ℝ
  m : ℝ
  t : ℝ
  nonneg : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  mean : ∀ j < 10, ∑ x, w x * z x j = 1
  sec : ∀ j < 10, ∑ x, w x * (z x j)^2 ≤ 5
  hm : 0 < m
  ht : 0 < t
  mu : ∑ x, w x*u x = m
  mv : ∑ x, w x*v x = t
  su : ∑ x, w x*(u x)^2 ≤ (1+1/800)*m^2
  sv : ∑ x, w x*(v x)^2 ≤ (1+1/800)*t^2
  hl : ∀ x, 0 ≤ loss x
  sl : ∑ x, w x * loss x ≤ 1/100

def Sample.good (s : Sample Ω) (x : Ω) : Prop :=
  0 < s.w x ∧ s.loss x < 1 ∧ s.m/2 < s.u x ∧ s.t/2 < s.v x ∧
    ∃ i < 10, ∃ j < 10, i < j ∧ 1/5 ≤ s.z x i ∧ 1/5 ≤ s.z x j

theorem Sample.choose (s : Sample Ω) : ∃ x, s.good x := by
  let c (x : Ω) := risk (s.u x) s.m + risk (s.v x) s.t + s.loss x
  have pos (x : Ω) : 0 ≤ c x :=
    add_nonneg (add_nonneg (risk_nonneg _ _) (risk_nonneg _ _)) (s.hl x)
  have cost : ∑ x, s.w x * c x ≤ 1/50 := by
    simp only [c,mul_add,sum_add_distrib]
    linarith only [expected_risk s.w s.u s.m (1/800) s.hm s.mass s.mu s.su,
      expected_risk s.w s.v s.t (1/800) s.ht s.mass s.mv s.sv,s.sl]
  obtain ⟨x,hx,hc,groups⟩ := ten_groups s.w s.z c s.nonneg s.mass s.mean s.sec pos cost
  unfold c at hc
  have left := risk_nonneg (s.u x) s.m
  have right := risk_nonneg (s.v x) s.t
  exact ⟨x,hx,by linarith only [hc,left,right],
    risk_pass _ _ s.hm (by linarith only [hc,right,s.hl x]),
    risk_pass _ _ s.ht (by linarith only [hc,left,s.hl x]),groups⟩

theorem Sample.word (s : Sample Ω) {a : ℕ → ℕ} (ha : Below a) (r h : ℕ)
    (place : ∀ x, s.good x → ∃ n, Nonempty (Layout a n r h)) :
    ∃ n, Inner (value a 0) n r h := by
  obtain ⟨x,hx⟩ := s.choose
  obtain ⟨n,⟨c⟩⟩ := place x hx
  exact ⟨n,c.read ha⟩

end Semi251
#print axioms Semi251.Sample.choose
#print axioms Semi251.Sample.word
