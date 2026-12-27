import NarrowOrbit

/-!
The interval 6/5 through 21/10 is separated from the whole
possible endpoint correction. No assumption about independent
prime gaps is involved.
-/
noncomputable section
namespace Collision251
open Remote251

variable {n i j : ℕ}

theorem pos_prime (n : ℕ) : (0:ℝ) < p n := by exact_mod_cast index_pos n

theorem bring_inside (v : 4096 ≤ n) {δ : ℝ}
    (a : 256 ≤ (n:ℝ)*δ) (b : (n:ℝ)*δ ≤ 520) :
    (p n:ℝ) ≤ 4*(2:ℝ)^(power n+1)*δ ∧
      512*(2:ℝ)^(power n+1)*δ ≤ 520*p n := by
  have nd : 0 < δ := pos_of_mul_pos_right (by linarith only [a]) (Nat.cast_nonneg _)
  obtain ⟨l,h⟩ := size_interval (by omega : 1024 ≤ n)
  constructor
  · linarith only [mul_lt_mul_of_pos_right h nd,mul_le_mul_of_nonneg_right a
      (Nat.cast_nonneg (α:=ℝ) (p n))]
  · linarith only [mul_le_mul_of_nonneg_right l nd.le,mul_le_mul_of_nonneg_right b
      (Nat.cast_nonneg (α:=ℝ) (p n))]

theorem narrow_word (v : 4096 ≤ n) (h : Endpoints n i j (power n))
    {z : ℤ} (a : 256 ≤ (n:ℝ)*diff classicalTotal i j z)
    (b : (n:ℝ)*diff classicalTotal i j z ≤ 520) : GoodWord n i j (power n) := by
  obtain ⟨t,u⟩ := bring_inside v a b
  obtain ⟨x,y⟩ := h
  have p' := pos_prime n
  have big : 4096*(p n:ℝ) ≤ n*(p n:ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast v) p'.le
  have d := (size_interval (by omega : 1024 ≤ n)).2
  have eq := exact_residue (i:=i) (j:=j) (k:=power n) (z:=z) rfl
    (by linarith only [p',t,x]) (by linarith only [p',u,y,d,big])
  have l : 6*(p n:ℝ) ≤ 5*residue i j (power n) := by
    rw [eq]
    linarith only [p',x,t]
  have r : 10*(residue i j (power n):ℝ) ≤ 21*p n := by
    rw [eq]
    linarith only [p',u,y]
  unfold GoodWord
  exact_mod_cast And.intro l r

theorem from_word (v : 4096 ≤ n) (h : Endpoints n i j (power n))
    (test : GoodWord n i j (power n)) :
    ∃ z : ℤ, 0 < diff classicalTotal i j z ∧
               (n:ℝ)*diff classicalTotal i j z ≤ 1200 := by
  obtain ⟨z,eq⟩ := realized_residue i j (power n)
  have l : 6*(p n:ℝ) ≤ 5*residue i j (power n) := by exact_mod_cast test.1
  have r : 10*(residue i j (power n):ℝ) ≤ 21*p n := by exact_mod_cast test.2
  have p' := pos_prime n
  have pos : 0 < diff classicalTotal i j z := by
    apply pos_of_mul_pos_right _ (by positivity : (0:ℝ) ≤ 2^(power n+1))
    linarith only [l,eq,h.2,p']
  refine ⟨z,pos,?_⟩
  have b := (size_interval (by omega : 1024 ≤ n)).2
  apply le_of_mul_le_mul_left _ p'
  linarith only [mul_lt_mul_of_pos_right b pos,eq,r,h.1,p']

end Collision251
#print axioms Collision251.bring_inside
#print axioms Collision251.narrow_word
#print axioms Collision251.from_word
