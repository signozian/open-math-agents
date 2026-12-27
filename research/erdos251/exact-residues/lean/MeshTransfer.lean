import CosetJoin

/-!
Let the terminal choices cover every odd mesh point of an interval.
Any preceding family that maps one interval to that interval with
many choices gives exact mesh coverage at the earlier boundary.
-/
noncomputable section
namespace Peak251
open Finset
open Classical

variable {α β : Type*}

def Cover (A : Finset α) (P : α → ℤ) (n count : ℕ) (I : Set ℝ) : Prop :=
  ∀ z : ℤ, Odd z → scaled z n ∈ I → count ≤ (A.filter fun x => P x = z).card

def Sends (A : Finset α) (P : α → ℤ) (n count : ℕ) (I J : Set ℝ) : Prop :=
  ∀ t ∈ I, count ≤ (A.filter fun x => 2^n*t-(P x:ℝ) ∈ J).card

theorem terminal_odd {z : ℤ} (o : Odd z) (a : ℤ) {k : ℕ} (p : 0 < k) :
    Odd (z-2^k*a) := by
  rw [Int.odd_sub]
  exact iff_of_true o (even_iff_two_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self 2 p.ne') _))

theorem residual (z a : ℤ) (n k : ℕ) :
    scaled (z-2^k*a) k = 2^n*scaled z (n+k)-a := by
  unfold scaled
  push_cast
  rw [pow_add]
  field_simp

theorem mesh_transfer [DecidableEq α] {A : Finset α} {B : Finset β}
    {P : α → ℤ} {Q : β → ℤ} {n k a b : ℕ} {I J : Set ℝ}
    (p : 0 < k) (h : Sends A P n a I J) (t : Cover B Q k b J) :
    Cover (A ×ˢ B) (fun z => 2^k*P z.1 + Q z.2) (n+k) (a*b) I := by
  intro z o loc
  apply le_trans (Nat.mul_le_mul_right b (h _ loc))
  apply row_sum
  intro x hx
  obtain ⟨mem,post⟩ := mem_filter.mp hx
  have c := t _ (terminal_odd o (P x) p) (by rw [residual z (P x) n k]; exact post)
  refine c.trans (card_le_card_of_injOn (fun y => (x,y)) ?_ ?_)
  · intro y hy
    obtain ⟨b₀,eq⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem,b₀⟩,?_⟩,rfl⟩
    change 2^k*P x+Q y=z
    rw [eq,add_sub_cancel]
  · intro y _ w _ eq
    exact congrArg Prod.snd eq

end Peak251
#print axioms Peak251.terminal_odd
#print axioms Peak251.residual
#print axioms Peak251.mesh_transfer
