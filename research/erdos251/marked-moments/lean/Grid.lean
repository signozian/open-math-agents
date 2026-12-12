import Quadrature

/-!
Extremal rays on an integer grid. We give an elementary proof by increasing
the number of zeros while preserving the upper bound on the functional.
-/
noncomputable section
namespace MarkedSieve
open Finset Polynomial
open scoped Polynomial

def nodes (S : Finset ℕ) := Lagrange.nodal S (fun j => (j:ℝ))

theorem node_deg (S : Finset ℕ) : (nodes S).natDegree = S.card :=
  Lagrange.natDegree_nodal

theorem node_in {S : Finset ℕ} {n : ℕ} (h : n ∈ S) : (nodes S).eval (n:ℝ) = 0 :=
  Lagrange.eval_nodal_at_node (v := fun j : ℕ => (j:ℝ)) h

theorem node_out {S : Finset ℕ} {n : ℕ} (h : n ∉ S) : (nodes S).eval (n:ℝ) ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro i hi eq
  have hn : n=i := by exact_mod_cast eq
  exact h (hn.symm ▸ hi)

theorem node_pos (S : Finset ℕ) (n : ℕ) (h : ∀ i ∈ S, i < n) :
    0 < (nodes S).eval (n:ℝ) := by
  rw [nodes,Lagrange.eval_nodal]
  exact prod_pos fun i hi => sub_pos.mpr (by exact_mod_cast h i hi)

theorem multiple (S : Finset ℕ) (P : ℝ[X]) (deg : P.natDegree ≤ S.card)
    (roots : ∀ i ∈ S, P.eval (i:ℝ) = 0) : ∃ a : ℝ, P = C a * nodes S := by
  obtain ⟨n,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (range (S.card+1)).card by simp)
  let a := P.eval (n:ℝ)/(nodes S).eval (n:ℝ)
  let V := insert n S
  refine ⟨a,sub_eq_zero.mp ?_⟩
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : V => (i.val:ℝ)) (by
      intro i j h
      change (i.val:ℝ) = j.val at h
      exact Subtype.ext (by exact_mod_cast h))
  · intro j
    rw [eval_sub,eval_mul,eval_C]
    rcases mem_insert.mp j.property with he | hj
    · rw [he]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (node_out hn)).symm
    · rw [roots _ hj,node_in hj,mul_zero,sub_zero]
  · have hd : (P-C a * nodes S).natDegree ≤ S.card :=
      (natDegree_sub_le _ _).trans (max_le deg ((natDegree_C_mul_le _ _).trans (node_deg _).le))
    rw [Fintype.card_coe,show V.card=S.card+1 from card_insert_of_notMem hn]
    omega

theorem grid_extreme (l t : ℝ) (r R : ℕ) (hl : 0 ≤ l)
    (ht : 0 < t) (ht1 : t ≤ 1) (gate : (1+t)*(r+2*l*t) ≤ 2*t*R)
    (S : Finset ℕ) (card : S.card = r+1) (sub : S ⊆ range (R+1))
    (P : ℝ[X]) (deg : P.natDegree ≤ r+1)
    (roots : ∀ i ∈ S, P.eval (i:ℝ) = 0) (pos : ∀ i ≤ R, 0 ≤ P.eval (i:ℝ)) :
    0 ≤ functional l P := by
  obtain ⟨a,eq⟩ := multiple S P (by omega) roots
  have le (i : ℕ) (hi : i ∈ S) : i ≤ R := Nat.le_of_lt_succ (mem_range.mp (sub hi))
  by_cases sign : 0 ≤ a
  · apply tsum_nonneg
    intro n
    apply mul_nonneg _ (show (0:ℝ) ≤ wt l n by unfold wt; positivity)
    by_cases small : n ≤ R
    · exact pos n small
    rw [eq,eval_mul,eval_C]
    exact mul_nonneg sign (node_pos S n fun i hi => (le i hi).trans_lt (by omega)).le
  have an := lt_of_not_ge sign
  have top : R ∈ S := by
    by_contra out
    have vp := node_pos S R (fun i hi => lt_of_le_of_ne (le i hi) (fun h => out (h ▸ hi)))
    have pr := pos R le_rfl
    rw [eq,eval_mul,eval_C] at pr
    exact (not_lt_of_ge pr) (mul_neg_of_neg_of_pos an vp)
  let Q := C (-a) * nodes (S.erase R)
  have shapeP : P = (C (R:ℝ)-X)*Q := by
    unfold Q nodes
    rw [eq,nodes,Lagrange.nodal_eq_mul_nodal_erase top,map_neg]
    ring
  have dQ : Q.natDegree ≤ r := by
    apply (natDegree_C_mul_le _ _).trans
    rw [node_deg,card_erase_of_mem top,card]
    omega
  have pQ (n : ℕ) : 0 ≤ Q.eval (n:ℝ) := by
    by_cases small : n < R
    · have h := pos n small.le
      rw [shapeP,eval_mul,eval_sub,eval_C,eval_X] at h
      exact nonneg_of_mul_nonneg_right h (sub_pos.mpr (by exact_mod_cast small))
    have vn := node_pos (S.erase R) n (fun i hi => by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have := le i mem
      omega)
    rw [show Q = C (-a) * nodes (S.erase R) from rfl,eval_mul,eval_C]
    exact (mul_pos (neg_pos.mpr an) vn).le
  rw [shapeP]
  exact endpoint_positive l t r R hl ht ht1 gate Q dQ pQ

/-- A direction with opposite signs at two unused points of the grid. -/
theorem perturbation (S : Finset ℕ) (i j : ℕ) (hi : i ∉ S) (hj : j ∉ S) (neq : i ≠ j) :
    ∃ V : ℝ[X], V.natDegree ≤ S.card+1 ∧ (∀ n ∈ S, V.eval (n:ℝ)=0) ∧
       V.eval (i:ℝ)=1 ∧ V.eval (j:ℝ)= -1 := by
  let U := nodes (insert j S)
  let W := nodes (insert i S)
  have hU : U.eval (i:ℝ) ≠ 0 := node_out (by simp [hi,neq])
  have hW : W.eval (j:ℝ) ≠ 0 := node_out (by simp [hj,Ne.symm neq])
  refine ⟨C (U.eval (i:ℝ))⁻¹*U-C (W.eval (j:ℝ))⁻¹*W,?_,?_,?_,?_⟩
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by rw [show U=nodes (insert j S) by rfl,
        node_deg,card_insert_of_notMem hj])
    · exact (natDegree_C_mul_le _ _).trans (by rw [show W=nodes (insert i S) by rfl,
        node_deg,card_insert_of_notMem hi])
  · intro n hn
    have x : U.eval (n:ℝ)=0 := node_in (mem_insert_of_mem hn)
    have y : W.eval (n:ℝ)=0 := node_in (mem_insert_of_mem hn)
    simp [eval_mul,eval_sub,x,y]
  · have z : W.eval (i:ℝ)=0 := node_in (mem_insert_self _ _)
    simp [eval_mul,eval_sub,z,hU]
  · have z : U.eval (j:ℝ)=0 := node_in (mem_insert_self _ _)
    simp [eval_mul,eval_sub,z,hW]

theorem decrease (l : ℝ) (q R : ℕ) (hq : q ≤ R)
    (S : Finset ℕ) (card : S.card < q) (sub : S ⊆ range (R+1))
    (P : ℝ[X]) (deg : P.natDegree ≤ q)
    (roots : ∀ i ∈ S, P.eval (i:ℝ) = 0) (pos : ∀ i ≤ R, 0 ≤ P.eval (i:ℝ)) :
    ∃ (Z : Finset ℕ) (Q : ℝ[X]), Z.card = S.card+1 ∧ Z ⊆ range (R+1) ∧
      Q.natDegree ≤ q ∧ (∀ i ∈ Z, Q.eval (i:ℝ) = 0) ∧
      (∀ i ≤ R, 0 ≤ Q.eval (i:ℝ)) ∧ functional l Q ≤ functional l P := by
  let V := range (R+1)
  have size : 1 < (V \ S).card := by
    rw [card_sdiff_of_subset sub,card_range]
    omega
  obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp size
  obtain ⟨hi,outi⟩ := mem_sdiff.mp hi
  obtain ⟨hj,outj⟩ := mem_sdiff.mp hj
  obtain ⟨A,degA,a0,ai,aj⟩ := perturbation S i j outi outj diff
  have good : ∃ H : ℝ[X], H.natDegree ≤ q ∧ (∀ n ∈ S, H.eval (n:ℝ)=0) ∧
      (∃ n ∈ V, 0 < H.eval (n:ℝ)) ∧ 0 ≤ functional l H := by
    rcases le_total 0 (functional l A) with h | h
    · exact ⟨A,by omega,a0,⟨i,hi,by rw [ai]; norm_num⟩,h⟩
    · refine ⟨-A,by rw [natDegree_neg]; omega,fun n hn => ?_,⟨j,hj,?_⟩,?_⟩
      · rw [eval_neg,a0 n hn,neg_zero]
      · rw [eval_neg,aj]; norm_num
      · have id : functional l (-A) = -functional l A := by
          unfold functional
          simp_rw [eval_neg,neg_mul]
          rw [tsum_neg]
        rw [id]; exact neg_nonneg.mpr h
  obtain ⟨H,dH,h0,⟨v,hv,pv⟩,val⟩ := good
  let U := V.filter (fun n : ℕ => 0 < H.eval (n:ℝ))
  have ne : U.Nonempty := ⟨v,mem_filter.mpr ⟨hv,pv⟩⟩
  obtain ⟨w,hw,minim⟩ := exists_min_image U (fun n : ℕ => P.eval (n:ℝ)/H.eval (n:ℝ)) ne
  obtain ⟨hw,pw⟩ := mem_filter.mp hw
  have out : w ∉ S := fun h => pw.ne' (h0 w h)
  let t := P.eval (w:ℝ)/H.eval (w:ℝ)
  have t0 : 0 ≤ t := div_nonneg (pos _ (Nat.le_of_lt_succ (mem_range.mp hw))) pw.le
  refine ⟨insert w S, P-C t*H, card_insert_of_notMem out,insert_subset hw sub,
    (natDegree_sub_le _ _).trans (max_le deg ((natDegree_C_mul_le _ _).trans dH)),?_,?_,?_⟩
  · intro n hn
    rw [eval_sub,eval_mul,eval_C]
    rcases mem_insert.mp hn with e | e
    · rw [e]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ pw.ne').symm
    rw [roots n e,h0 n e,mul_zero,sub_zero]
  · intro n hn
    rw [eval_sub,eval_mul,eval_C,sub_nonneg]
    rcases lt_or_ge 0 (H.eval (n:ℝ)) with hp | hp
    · exact (le_div_iff₀ hp).mp (minim n (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos t0 hp).trans (pos n hn)
  · rw [functional_sub]
    exact sub_le_self _ (mul_nonneg t0 val)

/-- Positivity on 0,...,R guarantees positivity of the full Poisson moment. -/
theorem grid_positive (l t : ℝ) (r R : ℕ) (hl : 0 ≤ l)
    (ht : 0 < t) (ht1 : t ≤ 1) (gate : (1+t)*(r+2*l*t) ≤ 2*t*R)
    (hq : r+1 ≤ R) (P : ℝ[X]) (deg : P.natDegree ≤ r+1)
    (pos : ∀ i : ℕ, i ≤ R → 0 ≤ P.eval (i:ℝ)) : 0 ≤ functional l P := by
  have step (k : ℕ) (S : Finset ℕ) (Q : ℝ[X]) (count : S.card+k = r+1)
      (sub : S ⊆ range (R+1)) (d : Q.natDegree ≤ r+1)
      (roots : ∀ i ∈ S, Q.eval (i:ℝ)=0) (positive : ∀ i ≤ R, 0 ≤ Q.eval (i:ℝ)) :
      0 ≤ functional l Q := by
    induction k generalizing S Q with
    | zero => exact grid_extreme l t r R hl ht ht1 gate S (by omega) sub Q d roots positive
    | succ k ih =>
      obtain ⟨T,F,card,ts,df,fr,fp,hf⟩ :=
        decrease l (r+1) R hq S (by omega) sub Q d roots positive
      exact (ih T F (by omega) ts df fr fp).trans hf
  exact step (r+1) ∅ P (by simp) (empty_subset _) deg (by simp) pos

theorem grid_large_order (l : ℝ) (r R : ℕ) (hl : 0 ≤ l) (gate : (r:ℝ)+2*l ≤ R)
    (hq : r+1 ≤ R) (P : ℝ[X]) (deg : P.natDegree ≤ r+1)
    (pos : ∀ i : ℕ, i ≤ R → 0 ≤ P.eval (i:ℝ)) : 0 ≤ functional l P :=
  grid_positive l 1 r R hl (by norm_num) le_rfl (by linarith) hq P deg pos

#print axioms MarkedSieve.decrease
#print axioms MarkedSieve.grid_positive
#print axioms MarkedSieve.grid_large_order

#print axioms MarkedSieve.grid_extreme
#print axioms MarkedSieve.perturbation
end MarkedSieve
