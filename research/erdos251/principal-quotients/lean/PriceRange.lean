import ShortFraction

/-!
Each licensed partial quotient controls an interval of denominators.
The final pair determines the signs backwards, and denominators move
forwards. This gives an interface for concatenating blocks.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

abbrev Basis := Col × Col

def allowance (C b : ℕ) := C*(b.log2+1)

def Separated (C : ℕ) (x : ℝ) (b : ℕ) : Prop :=
  ∀ z : ℤ, 1 < ((allowance C b:ℕ):ℝ)*b*|(b:ℝ)*x-z|

def Regular (U : Basis) : Prop :=
  Unity U.1 U.2 ∧ 0 < U.2.2 ∧ U.1.2 ≤ U.2.2

def Covers (C : ℕ) (U V : Basis) : Prop :=
  Regular U → Regular V ∧ U.2.2 ≤ V.2.2 ∧
  ∀ x : ℝ, Straddle x V.1 V.2 → Straddle x U.1 U.2 ∧
    ∀ b : ℕ, U.2.2 ≤ b → b < V.2.2 → Separated C x b

variable {C b c : ℕ} {U V W : Basis} {u v : Col} {x : ℝ}

theorem price_mono (C : ℕ) (h : b ≤ c) : allowance C b ≤ allowance C c := by
  unfold allowance
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right h) _)

theorem Unity.covers (h : Unity u v) (g : Straddle x u v)
    (p : 0 < u.2) (l : u.2 ≤ b) (t : b < v.2)
    (k : u.2+v.2 ≤ allowance C u.2 * u.2) : Separated C x b := by
  intro z
  have a := k.trans (Nat.mul_le_mul (price_mono C l) l)
  have a' : (u.2:ℝ)+v.2 ≤ (allowance C b:ℝ)*b := by exact_mod_cast a
  exact (h.price g p).trans_le (mul_le_mul a' (h.best g (p.trans_le l) t z)
    (abs_nonneg _) (by positivity))

theorem Covers.refl (C : ℕ) (U : Basis) : Covers C U U := by
  exact fun a => ⟨a,le_rfl,fun _ h => ⟨h,fun _ l t => False.elim (t.not_ge l)⟩⟩

theorem Covers.trans (a : Covers C U V) (d : Covers C V W) : Covers C U W := by
  intro h
  obtain ⟨hv,lv,av⟩ := a h
  obtain ⟨hw,lw,aw⟩ := d hv
  refine ⟨hw,lv.trans lw,?_⟩
  intro x s
  obtain ⟨y,f⟩ := aw x s
  obtain ⟨z,g⟩ := av x y
  refine ⟨z,fun b l r => ?_⟩
  rcases lt_or_ge b V.2.2 with i | i
  · exact g b l i
  exact f b i r

end Principal251
#print axioms Principal251.price_mono
#print axioms Principal251.Unity.covers
#print axioms Principal251.Covers.refl
#print axioms Principal251.Covers.trans
