import CommonOrder

/-!
Two excess paths on a common arithmetic grid agree forever after
a sufficiently long common interval without omissions if the later
omissions have height ratio at most one third. This part is deterministic.
-/
noncomputable section
namespace Limit251
open Remote251

structure Path (A : Set ℕ) (U : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ U i
  skip : ∀ i ∈ A, U (i+1) = U i - G i
  retain : ∀ i ∉ A, U (i+1) = 2*U i

def Bounded (U : ℕ → ℝ) (N : ℕ) := ∀ i ≥ N, U i < 3*G i
def Rare (A : Set ℕ) (N : ℕ) := ∀ i ≥ N, i ∈ A → 3*G (i+1) ≤ 2*G i
def Aligned (U : ℕ → ℝ) (d : ℕ) :=
  ∀ i : ℕ, ∃ a : ℤ, (d:ℝ)*(T i+U i) = (a:ℝ)

variable {A B : Set ℕ} {U V : ℕ → ℝ} {i l N d : ℕ}

theorem decide_omit (a : Path A U) (b : Path B V) (u : Rare A N) (v : Bounded V N)
    (p : N ≤ i) (e : U i = V i) (ha : i ∈ A) : i ∈ B := by
  by_contra no
  have lt := u i p ha
  have lo := a.nonneg (i+1)
  rw [a.skip i ha] at lo
  have hi := v (i+1) (by omega)
  rw [b.retain i no] at hi
  linarith only [e,lo,hi,lt]

theorem merge_at (a : Path A U) (b : Path B V) (ua : Rare A N) (ub : Rare B N)
    (va : Bounded U N) (vb : Bounded V N)
    (p : N ≤ i) (e : U i = V i) :
    ∀ j ≥ i, U j = V j ∧ (j ∈ A ↔ j ∈ B) := by
  have step (k : ℕ) (ge : i ≤ k) (eq : U k = V k) : k ∈ A ↔ k ∈ B :=
    ⟨decide_omit a b ua vb (p.trans ge) eq,decide_omit b a ub va (p.trans ge) eq.symm⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact ⟨e,step i le_rfl e⟩
  | succ j ge ih =>
    have h : U (j+1) = V (j+1) := by
      by_cases q : j ∈ A
      · rw [a.skip j q,b.skip j (ih.2.mp q),ih.1]
      · rw [a.retain j q,b.retain j (mt ih.2.mpr q),ih.1]
    exact ⟨h,step _ (by omega) h⟩

theorem pure_run (a : Path A U) (clean : ∀ j, i ≤ j → j < i+l → j ∉ A) :
    U (i+l) = 2^l * U i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,a.retain _ (clean _ (by omega) (by omega)),
      ih (fun j p q => clean j p (by omega)),pow_succ',mul_assoc]

theorem coalesce (a : Path A U) (b : Path B V) (ua : Rare A N) (ub : Rare B N)
    (va : Bounded U N) (vb : Bounded V N) (ha : Aligned U d) (hb : Aligned V d)
    (hd : 0 < d) (p : N ≤ i) (c : ∀ j, i ≤ j → j < i+l → j ∉ A ∪ B)
    (cost : 3*(d:ℝ)*G (i+l) < 2^l) :
    ∀ j ≥ i, U j = V j ∧ (j ∈ A ↔ j ∈ B) := by
  apply merge_at a b ua ub va vb p
  have len : N ≤ i+l := by omega
  have u := va _ len
  have v := vb _ len
  rw [pure_run a (fun j r s t => c j r s (Or.inl t))] at u
  rw [pure_run b (fun j r s t => c j r s (Or.inr t))] at v
  obtain ⟨z,eq⟩ := ha i
  obtain ⟨w,ew⟩ := hb i
  have dp : 0 < (d:ℝ) := by positivity
  have one (f : ℝ) (bounds : (2:ℝ)^l*f < 3*G (i+l)) : (d:ℝ)*f < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^l)
    linarith only [cost,mul_le_mul_of_nonneg_left bounds.le dp.le]
  have same : z = w := by
    by_contra ne
    have sep : (1:ℝ) ≤ |(z:ℝ)-w| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
    apply sep.not_gt
    rw [abs_lt]
    constructor <;> linarith only [eq,ew,one _ u,one _ v,mul_nonneg dp.le (a.nonneg i),
      mul_nonneg dp.le (b.nonneg i)]
  rw [same] at eq
  apply mul_left_cancel₀ dp.ne'
  linarith only [eq,ew]

end Limit251
#print axioms Limit251.decide_omit
#print axioms Limit251.merge_at
#print axioms Limit251.coalesce
