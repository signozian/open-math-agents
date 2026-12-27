import OrbitCrossing

/-!
An annulus, excluding zero, is reached at arbitrarily large ranks
by every irrational orbit. A rational point has a uniform minimum
positive displacement.
-/
noncomputable section
namespace Collision251
open Filter

structure PairAt (n i j : ℕ) : Prop where
  high : max i j = n
  left : n ≤ 2*i
  right : n ≤ 2*j
  distinct : i ≠ j

def Annulus (x : ℝ) (n : ℕ) : Prop :=
  ∃ i j : ℕ, PairAt n i j ∧ ∃ z : ℤ,
    1 ≤ (n:ℝ)*diff x i j z ∧ (n:ℝ)*diff x i j z ≤ 4

def Cofinal (A : ℕ → Prop) := ∀ N : ℕ, ∃ n ≥ N, A n

theorem irrational_visits {x : ℝ} (irr : Irrational x) : Cofinal (Annulus x) := by
  intro N
  let m := N+1
  have p : 0 < m := by unfold m; omega
  obtain ⟨i,j,li,ui,lj,uj,ne,z,a,b⟩ := close_pair irr p m
  let d := max i j
  have dp : 0 < d := by unfold d; omega
  have v : (d:ℝ) ≤ 2*m := by exact_mod_cast (show d ≤ 2*m by unfold d; omega)
  have k := mul_le_mul_of_nonneg_right v a.le
  have u : (d:ℝ)*diff x i j z ≤ 4 := by linarith only [k,b]
  obtain ⟨t,g,h⟩ := crosses linear dp a u
  refine ⟨d+t,by unfold d; omega,i+t,j+t,?_,2^t*z,?_⟩
  · unfold d
    constructor <;> omega
  · rw [translate]
    exact ⟨g,h⟩

theorem grid_lower {x : ℝ} {q : ℚ} (eq : x=(q:ℝ)) {i j : ℕ} {z : ℤ}
    (p : 0 < diff x i j z) : 1 ≤ (q.den:ℝ)*diff x i j z := by
  have e : (q.den:ℝ)*x=q.num := by
    rw [eq,Rat.cast_def]
    field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  let k : ℤ := (2^i-2^j)*q.num-q.den*z
  have h : (q.den:ℝ)*diff x i j z=(k:ℝ) := by
    unfold diff k
    push_cast
    rw [← e]
    ring
  have r : (0:ℝ)<k := h ▸ mul_pos (by exact_mod_cast q.den_pos) p
  rw [h]
  exact_mod_cast (show 1 ≤ k from (by exact_mod_cast r : 0 < k))

theorem misses {x : ℝ} {q : ℚ} (eq : x=(q:ℝ)) {n i j : ℕ} {z : ℤ}
    (large : 5*q.den < n) (l : 0 < (n:ℝ)*diff x i j z)
    (u : (n:ℝ)*diff x i j z ≤ 5) : False := by
  have d : 0 < diff x i j z :=
    pos_of_mul_pos_right l (Nat.cast_nonneg _)
  have b : 5*(q.den:ℝ) < n := by exact_mod_cast large
  linarith only [mul_lt_mul_of_pos_right b d,grid_lower eq d,u]

theorem orbit_iff (x : ℝ) : Irrational x ↔ Cofinal (Annulus x) := by
  refine ⟨irrational_visits,?_⟩
  intro h
  by_contra rat
  obtain ⟨q,eq⟩ := exists_rat_of_not_irrational rat
  obtain ⟨n,b,i,j,_,z,a,e⟩ := h (5*q.den+1)
  exact misses eq (by omega : 5*q.den < n)
    (lt_of_lt_of_le (by norm_num) a) (e.trans (by norm_num))

end Collision251
#print axioms Collision251.irrational_visits
#print axioms Collision251.grid_lower
#print axioms Collision251.misses
#print axioms Collision251.orbit_iff
