import ZeroPressure

/-!
A converse construction. Use column L as a universal escape
and put a charge of L on a large error at its current scale.
Only the existence proof needs the infinite real tails.
-/
noncomputable section
namespace Zero251
open Remote251

def far (n d L i x : ℕ) : Prop :=
  2*(L:ℝ)*2^i < 2^n * |(x:ℝ)-d*G i|

open Classical in
def escape (n d L i x : ℕ) : ℕ :=
  if i < n ∧ (L ≤ x ∨ far n d L i x) then L else 0

variable {n d L i x : ℕ}

theorem far_next (f : far n d L i x) (h : d*g i ≤ 2*x) :
    far n d L (i+1) (2*x-d*g i) := by
  have eq : ((2*x-d*g i:ℕ):ℝ)-d*G (i+1) = 2*((x:ℝ)-d*G i) := by
    rw [Nat.cast_sub h,G_succ]
    push_cast
    ring
  unfold far at *
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ]
  linarith only [f]

theorem far_end (u : (d:ℝ)*G n ≤ L) (v : x ≤ 2*L) : ¬ far n d L n x := by
  have w : (x:ℝ) ≤ 2*L := by exact_mod_cast v
  have l := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (G_nonneg n)
  have a : |(x:ℝ)-d*G n| ≤ 2*L := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) L]
  unfold far
  exact not_lt.mpr (by rw [mul_comm (2*(L:ℝ))]; exact mul_le_mul_of_nonneg_left a (by positivity))

theorem escape_le (n d L i x : ℕ) : escape n d L i x ≤ L := by
  unfold escape
  split <;> omega

theorem escape_table (pos : 0 < n) (u : (d:ℝ)*G n ≤ L)
    (start : ∀ x : ℕ, far n d L 0 x) :
    Table n d L L L (escape n d L) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x _
    rw [escape,if_pos ⟨pos,Or.inr (start x)⟩]
  · intro x _
    simp [escape]
  · intro i _ x _ _
    exact (escape_le ..).trans (Nat.le_add_right _ _)
  · intro i hi x hx h
    by_cases f : far n d L i x
    · have s := far_next f h
      have j : i+1 < n := by
        by_contra e
        rw [show i+1=n by omega] at s
        exact far_end u (by omega) s
      have w : L ≤ min (2*x-d*g i) L ∨ far n d L (i+1) (min (2*x-d*g i) L) := by
        rcases le_total L (2*x-d*g i) with l|l
        · exact Or.inl (le_min l le_rfl)
        · exact Or.inr (by rwa [min_eq_left l])
      have a : escape n d L (i+1) (min (2*x-d*g i) L) = L := by
        rw [escape,if_pos ⟨j,w⟩]
      rw [a]
      exact (escape_le ..).trans (Nat.le_add_left _ _)
    · have a : escape n d L i x = 0 := by simp [escape,hx.not_ge,f]
      rw [a]
      exact Nat.zero_le _
  · intro i _ y _ _
    exact (escape_le ..).trans (Nat.le_add_right _ _)
  · intro i _ y _ _
    exact (escape_le ..).trans (Nat.le_add_right _ _)

end Zero251
#print axioms Zero251.far_next
#print axioms Zero251.far_end
#print axioms Zero251.escape_table
