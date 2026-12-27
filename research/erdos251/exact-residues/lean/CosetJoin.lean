import PopulationUpper

/-!
A block giving all lifts of a class can use the preceding block for
the higher digits. The lower multiplicities multiply exactly.
-/
noncomputable section
namespace Peak251
open Finset
open Classical

variable {α β : Type*}

def fiber (F : Finset α) (w : α → ℤ) (m : ℕ) (R : ℤ) :=
  F.filter (fun x => (2:ℤ)^m ∣ R-w x)

def Fills (F : Finset α) (w : α → ℤ) (m d : ℕ) (c : ℤ) (L : ℕ) : Prop :=
  ∀ R : ℤ, (2:ℤ)^d ∣ R-c → L ≤ (fiber F w m R).card

def combine (w : α → ℤ) (u : β → ℤ) (k : ℕ) (p : β × α) :=
  2^k*w p.2 + u p.1

theorem compose_fills [DecidableEq β] {A : Finset α} {B : Finset β}
    {w : α → ℤ} {u : β → ℤ} {m d k t l r : ℕ} {c b : ℤ}
    (early : Fills A w m d c l) (late : Fills B u (k+d) t b r)
    (len : t ≤ k) :
    Fills (B ×ˢ A) (combine w u k) (k+m) t b (r*l) := by
  intro R hr
  have first : (2:ℤ)^t ∣ R-2^k*c-b := by
    rw [show R-2^k*c-b = (R-b)-2^k*c by ring]
    exact dvd_sub hr (dvd_mul_of_dvd_left (pow_dvd_pow 2 len) c)
  apply le_trans (Nat.mul_le_mul_right l (late _ first))
  apply row_sum
  intro y hy
  obtain ⟨yb,z,hz⟩ := mem_filter.mp hy
  have get := early (c+2^d*z) (by rw [add_sub_cancel_left]; exact dvd_mul_right ..)
  refine get.trans (card_le_card_of_injOn (fun x => (y,x)) ?_ ?_)
  · intro x hx
    obtain ⟨xa,v,hv⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨yb,xa⟩,v,?_⟩,rfl⟩
    change R - (2^k*w x+u y) = _
    rw [pow_add] at hz ⊢
    linear_combination hz + (2:ℤ)^k*hv
  · intro x _ x' _ h
    exact congrArg Prod.snd h

end Peak251
#print axioms Peak251.compose_fills
