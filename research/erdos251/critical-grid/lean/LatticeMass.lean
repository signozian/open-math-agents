import GridSum

/-!
All numerators are tested simultaneously. The grid may be translated
by any fixed real shift. The bound is independent of the number of
possible numerators and the number of omissions.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251
open Classical

def lattice (n d : ℕ) (u : ℝ) :=
  (range n).powerset.filter fun A =>
    ∃ a : ℤ, |(d:ℝ)*truncated A (2*n) - (a+u)| ≤ radius n/8

def endpoint (n d : ℕ) (u : ℝ) (a : ℤ) := ((a:ℝ)+u+radius n/8)/d

variable {n d : ℕ} {u : ℝ}

theorem lattice_cover (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n)
    {A : Finset ℕ} (v : A ∈ lattice n d u) :
    ∃ a : ℤ, share (refSum n) (endpoint n d u a) A n = 1 := by
  obtain ⟨sub,a,e⟩ := mem_filter.mp v
  have s := mem_powerset.mp sub
  obtain ⟨l,r⟩ := abs_le.mp e
  have dp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have a₁ : truncated A (2*n) ≤ endpoint n d u a := by
    rw [endpoint,le_div_iff₀ (by positivity : (0:ℝ)<d)]
    linarith only [r]
  have a₂ : endpoint n d u a-truncated A (2*n) ≤ radius n/4 := by
    rw [sub_le_iff_le_add,endpoint,div_le_iff₀ (by positivity : (0:ℝ)<d)]
    linarith only [l,mul_le_mul_of_nonneg_right dp (radius_pos n).le]
  have b : 0 < base (refSum n) n := by linarith only [h]
  refine ⟨a,?_⟩
  rw [share,terminal_offset s]
  apply psi_unit (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a₁)) b.le)
  rw [div_le_one b,mul_comm]
  have z := a₂.trans (div_le_div_of_nonneg_right (radius_anti (kept_small A n)) (by norm_num))
  rw [radius,div_right_comm] at z
  exact ((le_div_iff₀ (by positivity)).mp z).trans h

theorem majorize_sum {X : Type*} (T : Finset X) (w : X → ℝ) (g : ℤ → X → ℝ)
    (pos : ∀ x ∈ T, 0 ≤ w x) (gp : ∀ j x, 0 ≤ g j x)
    (pick : ∀ x ∈ T, ∃ j, g j x = 1) :
    ∃ D : Finset ℤ, ∑ x ∈ T, w x ≤ ∑ j ∈ D, ∑ x ∈ T, w x * g j x := by
  choose! a ha using pick
  refine ⟨T.image a,?_⟩
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have e : 0 ≤ w x := pos x hx
  have z : a x ∈ T.image a := mem_image_of_mem _ hx
  apply le_trans _ (single_le_sum (f:=fun j => w x * g j x)
    (fun j _ => mul_nonneg e (gp j x)) z)
  rw [ha x hx,mul_one]

theorem lattice_bound (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n) (u : ℝ) :
    ∑ A ∈ lattice n d u, mass (refSum n) A ≤ 1 + 4*d*base (refSum n) 0 := by
  have high : 0 < base (refSum n) n := by linarith only [h]
  have pos := base_pos high (Nat.zero_le n)
  let R := (d:ℝ)*base (refSum n) 0
  let s := fun a : ℤ => (endpoint n d u a-refSum n)/base (refSum n) 0
  have sep (i j : ℤ) (e : i < j) : 1 ≤ R*(s j-s i) := by
    have l : (1:ℝ) ≤ (j:ℝ)-i := by exact_mod_cast (show (1:ℤ) ≤ j-i by omega)
    have b : R*(s j-s i) = (j:ℝ)-i := by
      unfold R s endpoint
      field_simp
      ring
    rwa [b]
  obtain ⟨D,l⟩ := majorize_sum (lattice n d u) (mass (refSum n))
    (fun a A => share (refSum n) (endpoint n d u a) A n)
    (fun _ e => (mass_pos high (mem_powerset.mp (mem_filter.mp e).1)).le)
    (fun _ _ => psi_pos _) (fun _ e => lattice_cover hd h e)
  apply l.trans
  rw [mul_assoc 4]
  apply le_trans _ (finite_grid (by unfold R; positivity : 0 < R) s sep D)
  apply sum_le_sum
  intro a _
  apply le_trans _ (whole high (endpoint n d u a))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ e _ =>
    mul_nonneg (mass_pos high (mem_powerset.mp e)).le (psi_pos _)

end Limit251
#print axioms Limit251.lattice_cover
#print axioms Limit251.majorize_sum
#print axioms Limit251.lattice_bound
