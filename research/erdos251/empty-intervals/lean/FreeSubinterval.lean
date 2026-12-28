import ThinPhase

/-!
The small support estimate leaves an entire interval of consecutive
multipliers with no hit for any mask. Both endpoints are specified
by the input length up to the index of one subinterval.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

def emptyRun (n a w : ℕ) : Prop :=
  ∀ m ∈ Ico a (a+w), ∀ A ⊆ range n, ¬ Hit n m A

variable {n t a L U R w : ℕ}

theorem whole_block (F : Finset ℕ) (p : 0 < w) (h : F.card < R) (a : ℕ) :
    ∃ r < R, ∀ m ∈ Ico (a+r*w) (a+r*w+w), m ∉ F := by
  let f := fun m => (m-a)/w
  have z : ¬range R ⊆ F.image f := by
    intro s
    have u := (card_le_card s).trans card_image_le
    rw [card_range] at u
    exact h.not_ge u
  obtain ⟨r,s,v⟩ := not_subset.mp z
  refine ⟨r,mem_range.mp s,?_⟩
  intro m hm e
  obtain ⟨l,u⟩ := mem_Ico.mp hm
  have g : r ≤ (m-a)/w := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have k : (m-a)/w < r+1 := (Nat.div_lt_iff_lt_mul p).mpr
    (by rw [Nat.succ_mul];omega)
  exact v (mem_image.mpr ⟨m,e,show f m=r by unfold f;omega⟩)

theorem get_run (p : 0 < w) (h : (allHits n L U).card < R)
    (a : L+R*w ≤ U+1) :
    ∃ x ≥ L, x+w ≤ U+1 ∧ emptyRun n x w := by
  obtain ⟨j,t,v⟩ := whole_block _ p h L
  have e := Nat.mul_le_mul_right w (show j+1 ≤ R from t)
  rw [Nat.succ_mul] at e
  refine ⟨L+j*w,by omega,by omega,?_⟩
  intro m hm A s b
  obtain ⟨l,r⟩ := mem_Ico.mp hm
  exact v m hm (support_iff.mpr ⟨by omega,by omega,A,mem_powerset.mpr s,b⟩)

theorem polynomial_cost (h : 64 ≤ t) : 3+5*(57*t+1)*(251*t+1) < 2^t := by
  induction t,h using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith only [ih,ht,Nat.mul_le_mul ht (le_refl t)]

def Blank (t : ℕ) : Prop :=
  ∃ x ≥ 2^(250*t), x+2^(55*t) ≤ 2*2^(250*t) ∧ emptyRun (251*t) x (2^(55*t))

theorem good_blank (h : 64 ≤ t) (g : good classicalTotal t) : Blank t := by
  let M := 2^(250*t)
  have p : 0 < M := by unfold M;positivity
  have v : 2*M < 2^(251*t) := by
    unfold M
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have b := all_estimate h g (by exact le_rfl : 2^(250*t) ≤ M)
    (by omega : M ≤ 2*M-1) (by omega) (by omega)
  have z := Nat.mul_lt_mul_of_pos_right (polynomial_cost h) (by positivity : 0 < 2^(194*t))
  rw [← pow_add,show t+194*t=195*t by omega] at z
  have q : M+2^(195*t)*2^(55*t) ≤ (2*M-1)+1 := by
    rw [← pow_add,show 195*t+55*t=250*t by omega]
    change M+M ≤ _
    omega
  obtain ⟨x,l,r,e⟩ := get_run (by positivity) (b.trans_lt z) q
  exact ⟨x,l,by change x+_ ≤ 2*M;omega,e⟩

end Interval251
#print axioms Interval251.whole_block
#print axioms Interval251.get_run
#print axioms Interval251.polynomial_cost
#print axioms Interval251.good_blank
