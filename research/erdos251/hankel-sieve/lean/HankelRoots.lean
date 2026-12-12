import HankelEnergy

/-!
A finite complex polynomial obeying the coefficient equations cannot
have a root anywhere in the closed unit disk when the Hankel matrix
is a strict contraction.
-/
noncomputable section
namespace Hankel251
open Finset
open scoped ComplexConjugate

def action (d : ℕ) (b u : ℕ → ℂ) (i : ℕ) := ∑ j ∈ range d, b (i+j)*conj (u j)

def Strict (d : ℕ) (b : ℕ → ℂ) : Prop :=
  ∀ u : ℕ → ℂ, (∃ i < d, u i ≠ 0) →
    ∑ i ∈ range d, ‖action d b u i‖^2 < ∑ i ∈ range d, ‖u i‖^2

def value (d : ℕ) (p : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range (d+1), p i * z^i

def quot (p : ℕ → ℂ) (a : ℂ) : ℕ → ℂ
  | 0 => p 0
  | j+1 => p (j+1) + a * quot p a j

theorem quot_eq (d : ℕ) (p : ℕ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    quot p z⁻¹ d * z^d = value d p z := by
  induction d with
  | zero => simp [quot,value]
  | succ d ih =>
    rw [quot,pow_succ, value, sum_range_succ, ← value, ← ih, pow_succ]
    field_simp
    ring

theorem nonzero_const (d : ℕ) (b p : ℕ → ℂ) (contract : Strict d b)
    (coef : ∀ i < d, p (i+1) = action d b p i)
    (one : value d p 1 = 1) : p 0 ≠ 0 := by
  intro zero
  have ex : ∃ i < d, p i ≠ 0 := by
    by_contra! h
    have hu (i : ℕ) : action d b p i = 0 := by
      exact sum_eq_zero fun j hj => by rw [h j (mem_range.mp hj),map_zero,mul_zero]
    have vanish : value d p 1 = 0 := by
      apply sum_eq_zero
      intro i hi
      have le := mem_range.mp hi
      cases i with
      | zero => rw [zero,zero_mul]
      | succ i => rw [coef i (by omega),hu,zero_mul]
    exact zero_ne_one (vanish.symm.trans one)
  have strict := contract p ex
  have eq : ∑ i ∈ range d, ‖action d b p i‖^2 =
      ∑ i ∈ range d, ‖p (i+1)‖^2 :=
    sum_congr rfl fun i hi => by rw [coef i (mem_range.mp hi)]
  have tel := telescope d (fun i => ‖p i‖^2)
  rw [sum_sub_distrib] at tel
  simp only [zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow, sub_zero] at tel
  rw [eq] at strict
  linarith [sq_nonneg ‖p d‖]

theorem quotient_action (d : ℕ) (b p : ℕ → ℂ) (a : ℂ)
    (out : ∀ i ≥ d, b i = 0) (i : ℕ) :
    action d b p i = action d b (quot p a) i - conj a * action d b (quot p a) (i+1) := by
  let f (j : ℕ) := b (i+j) * conj (quot p a j) - b (i+j)*conj (p j)
  have z : f 0 = 0 := by simp [f,quot]
  have z' : f d = 0 := by simp [f,out (i+d) (by omega)]
  have eq (j : ℕ) : f (j+1) = conj a * (b (i+1+j) * conj (quot p a j)) := by
    simp only [f,quot,map_add,map_mul,show i+(j+1)=i+1+j by omega]
    ring
  have tel := Finset.sum_range_sub f d
  rw [sum_sub_distrib,z,z',sub_zero,sub_eq_zero] at tel
  simp only [eq,← mul_sum] at tel
  have diff : ∑ j ∈ range d, f j = action d b (quot p a) i - action d b p i := by
    simp only [f,sum_sub_distrib,action]
  rw [diff] at tel
  change conj a * action d b (quot p a) (i+1) = _ at tel
  rw [tel]
  ring

theorem zero_free (d : ℕ) (b p : ℕ → ℂ) (out : ∀ i ≥ d, b i = 0)
    (contract : Strict d b) (coef : ∀ i < d, p (i+1) = action d b p i)
    (one : value d p 1 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : value d p z ≠ 0 := by
  have constant := nonzero_const d b p contract coef one
  intro root
  by_cases dz : d = 0
  · subst d
    exact constant (by simpa [value] using root)
  have nz : z ≠ 0 := by
    intro zz
    rw [value, sum_range_succ',zz] at root
    simp [pow_succ] at root
    exact constant root
  let u := quot p z⁻¹
  let v := action d b u
  have last : u d = 0 :=
    (mul_eq_zero.mp ((quot_eq d p z nz).trans root)).resolve_right (pow_ne_zero d nz)
  have vlast : v d = 0 :=
    sum_eq_zero fun j _ => by rw [out (d+j) (by omega),zero_mul]
  have ha : 1 ≤ ‖z⁻¹‖ := by
    rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr nz)]
    exact hz
  have step (i : ℕ) (hi : i < d) :
      z⁻¹*u i + v i = u (i+1) + conj z⁻¹*v (i+1) := by
    change z⁻¹*u i + v i = p (i+1) + z⁻¹*u i + conj z⁻¹*v (i+1)
    rw [coef i hi,quotient_action d b p z⁻¹ out]
    unfold v u
    ring
  exact no_factor d z⁻¹ u v last vlast ha step (contract u ⟨0,by omega,constant⟩)

end Hankel251

#print axioms Hankel251.quot_eq
#print axioms Hankel251.nonzero_const
#print axioms Hankel251.quotient_action
#print axioms Hankel251.zero_free
