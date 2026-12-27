import RemoteOrder

/-!
Transfer a separated pair of 64-bit residues to a nonintegral
difference of the real tails. The interval errors are one-sided.
-/
noncomputable section
namespace LocalShift251
open Remote251

def Limb (x : ℝ) (code : ℤ) : Prop :=
  ∃ a : ℤ, 0 ≤ 2^64*x-(2^64*a+code) ∧ 2^64*x-(2^64*a+code) ≤ 2

def Apart (x y : ℤ) : Prop :=
  ∀ t : ℤ, 2 < |x-y-2^64*t|

theorem separate {x y : ℝ} {u v : ℤ} (a : Limb x u) (b : Limb y v) (g : Apart u v)
    (z : ℤ) : x-y≠z := by
  obtain ⟨s,p,q⟩ := a
  obtain ⟨t,r,l⟩ := b
  intro eq
  have k : |(u:ℝ)-v-2^64*((z-s+t:ℤ):ℝ)| ≤ 2 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  apply (g (z-s+t)).not_ge
  exact_mod_cast k

theorem apart_of_interval {x y : ℤ} (h : 2 < |x-y|) (l : |x-y|+2 < 2^64) :
    Apart x y := by
  intro t
  by_cases ht : t=0
  · simpa only [ht,mul_zero,sub_zero] using h
  have a := abs_le.mp (show |x-y| ≤ 2^64-3 by omega)
  rw [lt_abs]
  rcases lt_or_gt_of_ne ht with m|m
  · left
    omega
  · right
    omega

theorem separated_codes {a m : ℕ} (codes : ℕ → ℤ)
    (c : ∀ b : ℕ, b ≤ a → a ≤ b+m → Limb (T b) (codes b))
    (g : ∀ e : ℕ, 0 < e → e ≤ m → e ≤ a → Apart (codes a) (codes (a-e))) :
    NoReturn a m := by
  intro b e sum l u z
  have v := g e l u (by omega)
  rw [show a-e=b by omega] at v
  exact separate (c a le_rfl (by omega)) (c b (by omega) (by omega)) v z

end LocalShift251
#print axioms LocalShift251.separate
#print axioms LocalShift251.apart_of_interval
#print axioms LocalShift251.separated_codes
