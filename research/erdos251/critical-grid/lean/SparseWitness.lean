import Coalescence

/-!
One positive excess path with an aligned initial value and long
runs of keeps would suffice for the complete ordered prime list.
Here the proof needs no restriction on the individual omissions.
-/
noncomputable section
namespace Limit251
open Remote251 Erase251 Zero251

variable {A : Set ℕ} {U : ℕ → ℝ} {d : ℕ} {a : ℤ}

theorem Path.align (p : Path A U) (eq : (d:ℝ)*(classicalTotal+U 0) = a) :
    Aligned U d := by
  intro i
  induction i with
  | zero =>
    refine ⟨a,?_⟩
    simpa [T,pre,classicalTotal_eq] using eq
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    by_cases h : i ∈ A
    · refine ⟨z,?_⟩
      rw [p.skip i h]
      linarith only [hz,congrArg (fun y : ℝ => d*y) (progress i)]
    · refine ⟨2*z-(d:ℤ)*Remote251.p i,?_⟩
      rw [p.retain i h,orig]
      push_cast
      linarith only [hz]

theorem Path.positive (p : Path A U) (unbounded : ∀ i, ∃ j ≥ i, j ∈ A) (i : ℕ) :
    0 < U i := by
  obtain ⟨j,le,hj⟩ := unbounded i
  induction le using Nat.decreasingInduction with
  | self =>
    have y := p.nonneg (j+1)
    rw [p.skip j hj] at y
    exact (G_pos j).trans_le (sub_nonneg.mp y)
  | of_succ k _ ih =>
    by_cases h : k ∈ A
    · have y := p.nonneg (k+1)
      rw [p.skip k h] at y
      exact (G_pos k).trans_le (sub_nonneg.mp y)
    · rw [p.retain k h] at ih
      linarith only [ih]

def Witness : Prop :=
  ∃ (A : Set ℕ) (U : ℕ → ℝ) (d : ℕ) (a : ℤ),
    0 < d ∧ Path A U ∧ (d:ℝ)*(classicalTotal+U 0) = a ∧
    (∀ i, ∃ j ≥ i, j ∈ A) ∧
    ∀ q : ℕ, ∃ i l : ℕ, (q:ℝ)*U (i+l) < 2^l ∧ ∀ j, i ≤ j → j < i+l → j ∉ A

theorem sparse_sufficient (h : Witness) : Irrational classicalTotal := by
  obtain ⟨A,U,d,a,hd,p,eq,unbounded,clean⟩ := h
  by_contra no
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational no
  have grid : (q.den:ℝ)*classicalTotal = (q.num:ℝ) := by
    rw [hq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  obtain ⟨i,l,t,c⟩ := clean (d*q.den)
  obtain ⟨z,hz⟩ := p.align eq i
  have y : (q.den:ℝ)*T i = 2^i*(q.num:ℝ)-q.den*pre i := by
    rw [T,← classicalTotal_eq,← grid]
    ring
  let w : ℤ := q.den*z - d*((2:ℤ)^i*q.num-q.den*(pre i:ℤ))
  have value : (w:ℝ) = (d:ℝ)*q.den*U i := by
    unfold w
    push_cast
    linarith only [congrArg (fun x : ℝ => q.den*x) hz,congrArg (fun x : ℝ => d*x) y]
  have u : 0 < U i := p.positive unbounded i
  have b : 0 < q.den := q.den_pos
  have hp : (0:ℝ) < w := by rw [value]; positivity
  have v : 1 ≤ (w:ℝ) := by
    have m : (0:ℤ) < w := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ w by omega)
  rw [value] at v
  rw [pure_run p c] at t
  push_cast at t
  linarith only [t,mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 2^l)]

theorem witness_target (h : Witness) : type_of% @Erdos251.erdos_251 :=
  pinned (necessary (sparse_sufficient h))

end Limit251
#print axioms Limit251.Path.align
#print axioms Limit251.Path.positive
#print axioms Limit251.sparse_sufficient
#print axioms Limit251.witness_target
