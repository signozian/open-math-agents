import Advantage

/-!
Squarefree harmonic mass for the divisor test. These five declarations
come from a proved step for Problem 396, with source links from the LTS wiki.
-/

namespace SquarefreeHarmonic396
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L46-L46 (via LTS Wiki)
noncomputable def harmonic (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, 1/(n:ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L47-L47 (via LTS Wiki)
noncomputable def mass (N : ℕ) : ℝ := ∑ n ∈ (Ioc 0 N).filter Squarefree, 1/(n:ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L49-L62 (via LTS Wiki)
theorem square_sum (N : ℕ) : (∑ n ∈ Ioc 0 (N+1), 1/(n:ℝ)^2)+(1:ℝ)/((N:ℝ)+1) ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show Ioc 0 ((N+1)+1) = insert (N+2) (Ioc 0 (N+1)) by ext i; simp; omega]
    rw [sum_insert (by simp)]
    push_cast at ih ⊢
    have a : 0 < (N:ℝ)+1 := by positivity
    have b : 0 < (N:ℝ)+2 := by positivity
    have inc : 1/((N:ℝ)+2)^2+1/(N+2:ℝ) ≤ 1/(N+1:ℝ) := by
      field_simp
      linarith
    rw [show (N:ℝ)+1+1=N+2 by ring]
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L64-L98 (via LTS Wiki)
theorem harmonic_le_mass (N : ℕ) : harmonic N ≤ 2*mass N := by
  classical
  let S := Ioc 0 N
  let Q := S.filter Squarefree
  let V := S ×ˢ Q
  let v : ℕ × ℕ → ℕ := fun t => t.1^2*t.2
  have nonneg (n : ℕ) : 0 ≤ 1/(n:ℝ) := by positivity
  have sub : S ⊆ V.image v := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    obtain ⟨a,b,ap,bp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos lo
    have ab : a ≤ n := eq ▸ Nat.le_mul_of_pos_left a (pow_pos bp _)
    have bb : b ≤ n := calc
      b ≤ b^2 := by nlinarith
      _ ≤ n := eq ▸ Nat.le_mul_of_pos_right _ ap
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_Ioc.mpr ⟨bp,bb.trans hi⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨ap,ab.trans hi⟩,sf⟩⟩,eq⟩
  have harm : harmonic N ≤ ∑ t ∈ V, 1/(v t:ℝ) := calc
    _ ≤ ∑ n ∈ V.image v, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nonneg i)
    _ ≤ _ := sum_image_le_of_nonneg (fun i _ => nonneg i)
  have fac : (∑ t ∈ V, 1/(v t:ℝ)) = (∑ b ∈ S, 1/(b:ℝ)^2)*mass N := by
    simp only [V,sum_product,v,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv_rev,Finset.mul_sum,
      Finset.sum_mul, mass,Q,S]
    rw [sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [fac] at harm
  have bound : (∑ b ∈ S, 1/(b:ℝ)^2) ≤ 2 := by
    have larger : S ⊆ Ioc 0 (N+1) := by intro x hx; obtain ⟨l,r⟩ := mem_Ioc.mp hx; exact mem_Ioc.mpr ⟨l,by omega⟩
    apply (sum_le_sum_of_subset_of_nonneg (f:=fun b : ℕ => 1/(b:ℝ)^2) larger (fun i _ _ => by positivity)).trans
    linarith [square_sum N,show (0:ℝ) ≤ 1/((N:ℝ)+1) by positivity]
  exact harm.trans (mul_le_mul_of_nonneg_right bound (by dsimp [mass]; positivity))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L100-L124 (via LTS Wiki)
theorem dyadic_lower (h : ℕ) : (h:ℝ)/2 ≤ harmonic (2^h) := by
  induction h with
  | zero => norm_num [harmonic]
  | succ h ih =>
    let a := 2^h
    have ap : 0<a := pow_pos (by decide) _
    have split : Ioc 0 (2*a)= Ioc 0 a ∪ Ioc a (2*a) := by ext i; simp; omega
    have disj : Disjoint (Ioc 0 a) (Ioc a (2*a)) := by
      apply disjoint_left.mpr
      intro i hl hr
      have := (mem_Ioc.mp hl).2
      have := (mem_Ioc.mp hr).1
      omega
    have sq (n : ℕ) (hn : n∈Ioc a (2*a)) : 1/(2*(a:ℝ)) ≤ 1/(n:ℝ) := by
      obtain ⟨l,r⟩ := mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast r)
    have block := sum_le_sum sq
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*a-a=a by omega] at block
    have ar : (0:ℝ)<a := by exact_mod_cast ap
    have exactHalf : (a:ℝ)*(1/(2*(a:ℝ)))=1/2 := by field_simp
    rw [exactHalf] at block
    change (h:ℝ)/2 ≤ ∑ n ∈ Ioc 0 a, 1/(n:ℝ) at ih
    rw [harmonic,show 2^(h+1)=2*a by dsimp [a]; ring,split,sum_union disj]
    push_cast
    linarith

#print axioms SquarefreeHarmonic396.harmonic_le_mass
#print axioms SquarefreeHarmonic396.dyadic_lower
end SquarefreeHarmonic396
