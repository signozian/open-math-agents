import FiniteDual
import GridPrice

/-!
Represent the grid price inequality by two nonnegative coefficient
arrays. Their difference reproduces the priced tail evaluations.
-/
noncomputable section
namespace Joint251
open Finset Polynomial
open scoped Polynomial
open MarkedSieve (wt)

abbrev Poly (q : ℕ) := ↥(degreeLE ℝ (q : WithBot ℕ))
abbrev Input (q : ℕ) := (ℕ → Poly q) × (ℕ → ℝ)
abbrev Cell := ℕ × ℕ × Bool

def testPrice (q : ℕ) : Input q →ₗ[ℝ] (Cell → ℝ) where
  toFun x v := if v.2.2 then (x.1 v.1).val.eval (v.2.1:ℝ)
    else x.2 v.2.1 - (x.1 v.1).val.eval (v.2.1:ℝ)
  map_add' := by
    intro x y
    ext v
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,eval_add]
    split <;> ring
  map_smul' := by
    intro a x
    ext v
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul_of_tower,
      eval_smul,RingHom.id_apply,smul_eq_mul]
    split <;> ring

def price (K R q : ℕ) (l : ℝ) : Input q →ₗ[ℝ] ℝ where
  toFun x := (∑ j ∈ range (R+1), x.2 j * wt l j) +
    ∑ t ∈ Ioc R K, (x.1 t).val.eval (t:ℝ) * wt l t
  map_add' := by
    intro x y
    simp [add_mul,sum_add_distrib]
    ring
  map_smul' := by
    intro a x
    simp [eval_smul,smul_eq_mul,mul_add,mul_sum,mul_assoc]

def cells (K R : ℕ) : Finset Cell := Ioc R K ×ˢ (range (R+1) ×ˢ univ)

theorem price_weights {K R q : ℕ} {l : ℝ} (hl : 0 ≤ l) (qr : q ≤ R)
    (rk : R < K) (grid : Accepts q R l) :
    ∃ b : Cell → ℝ, (∀ i, 0 ≤ b i) ∧
      ∀ x : Input q, price K R q l x =
        ∑ t ∈ Ioc R K, ∑ j ∈ range (R+1),
          (b (t,j,true) * (x.1 t).val.eval (j:ℝ) +
            b (t,j,false) * (x.2 j - (x.1 t).val.eval (j:ℝ))) := by
  have unit : ∃ w, ∀ i ∈ cells K R, testPrice q w i = 1 := by
    let p : Poly q := ⟨1,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp (by simp))⟩
    refine ⟨(fun _ => p,fun _ => 2),?_⟩
    intro i _
    norm_num [testPrice,p]
  have good (x : Input q) (nonneg : ∀ i ∈ cells K R, 0 ≤ testPrice q x i) :
      0 ≤ price K R q l x := by
    apply price_bound hl qr rk grid x.2 (fun t => (x.1 t).val)
    intro t ht
    refine ⟨natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (x.1 t).property),?_⟩
    intro j hj
    have mem (e : Bool) : (t,j,e) ∈ cells K R :=
      mem_product.mpr ⟨ht,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_univ _⟩⟩
    exact ⟨nonneg _ (mem true), sub_nonneg.mp (nonneg _ (mem false))⟩
  obtain ⟨b,hb,eq⟩ := finite_dual (testPrice q) (price K R q l) (cells K R) good unit
  refine ⟨b,hb,fun x => ?_⟩
  rw [eq]
  simp [cells,sum_product,testPrice]

theorem priced_table {K R q : ℕ} {l : ℝ} (hl : 0 ≤ l) (qr : q ≤ R)
    (rk : R < K) (grid : Accepts q R l) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ t ∈ Ioc R K, ∀ P : ℝ[X], P.natDegree ≤ q →
        (∑ j ∈ range (R+1), a t j * P.eval (j:ℝ)) = P.eval (t:ℝ) * wt l t) ∧
      (∀ j ≤ R, (∑ t ∈ Ioc R K, max (-(a t j)) 0) ≤ wt l j) := by
  obtain ⟨b,hb,eq⟩ := price_weights hl qr rk grid
  let a (t j : ℕ) := b (t,j,true) - b (t,j,false)
  refine ⟨a,?_,?_⟩
  · intro t ht P hP
    let p : Poly q := ⟨P,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hP)⟩
    let x : Input q := (fun u => if t = u then p else 0,0)
    have reprice : price K R q l x = P.eval (t:ℝ) * wt l t := by
      simp [x,price,apply_ite,ite_mul,ht,p]
    rw [← reprice,eq,sum_eq_single_of_mem t ht]
    · refine sum_congr rfl fun j _ => ?_
      simp [x,p,a]
      ring
    · intro u _ hu
      simp [x,Ne.symm hu]
  · intro j hj
    let x : Input q := (0,fun i => if j = i then 1 else 0)
    have reprice : price K R q l x = wt l j := by
      simp [price,x,ite_mul,show j ∈ range (R+1) from mem_range.mpr (by omega)]
    rw [← reprice,eq]
    apply sum_le_sum
    intro t _
    simp only [x,Pi.zero_apply,Submodule.coe_zero,eval_zero,mul_zero,zero_add,sub_zero]
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp only [if_true,mul_one]
      exact max_le (by unfold a; linarith [hb (t,j,true)]) (hb _)
    · intro i _ hi
      simp [Ne.symm hi]

end Joint251
#print axioms Joint251.priced_table
