import ParitySlices

/-!
A single shift close to a half turn with a small relative
boundary cost controls both parity classes.
-/
noncomputable section
namespace Carry251
open Finset

variable {Q a i : ℕ}

structure HalfStep (x : ℝ) (M : ℕ) (E : ℝ) : Prop where
  step : ∃ d : ℕ, ∃ z : ℤ, 1/2 ≤ (z:ℝ)-d*x ∧
    4*E*((z:ℝ)-d*x-1/2) ≤ 1 ∧ 4*E*d ≤ M

theorem HalfStep.side {M : ℕ} {x E : ℝ} (p : 0 ≤ E)
    (s : HalfStep x M E) (c : ℝ) :
    E*(2*(∑ t ∈ Icc 1 M, cut c (t*x))-M) ≤ M := by
  obtain ⟨d,z,l,u,r⟩ := s.step
  have a := cut_bound l c M
  have b := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [r,b,mul_le_mul_of_nonneg_left a p]

theorem HalfStep.balance {E : ℝ} (p : 0 ≤ E)
    (s : HalfStep (slope Q a i) (4*2^Q) E) :
    E*|2*((missing Q a i).card:ℝ)-(menu Q).card| ≤ (menu Q).card := by
  let x := slope Q a i
  let M : ℕ := 4*2^Q
  have z : (∑ t ∈ Icc 1 M, cut (1/4) (t*x)) +
      (∑ t ∈ Icc 1 M, cut (1/4+1/2) (t*x))=M := by
    rw [← sum_add_distrib]
    simp only [cut_complement,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  rw [count_cut,menu_size,menu]
  change E*|2*(∑ t ∈ Icc 1 M, cut (1/4) (t*x))-(M:ℝ)| ≤ (M:ℝ)
  have b := s.side p (1/4)
  have c := s.side p (1/4+1/2)
  rw [← abs_of_nonneg p,← abs_mul,abs_le]
  constructor
  · linarith only [c,congrArg (fun y : ℝ => E*y) z]
  · exact b

end Carry251
#print axioms Carry251.HalfStep.side
#print axioms Carry251.HalfStep.balance
