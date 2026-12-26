import BranchMass

/-!
After a fixed prefix with j retained primes, the tested grid spacing
is multiplied by 2^j. The upper estimate can be summed separately
over different choices of this stopping prefix.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251
open Classical

variable {n d m : ℕ} {u : ℝ} {E : Finset ℕ}

def targets (n d : ℕ) (u : ℝ) (m : ℕ) (E : Finset ℕ) :=
  (lattice n d u).filter (fun A => A ∩ range m = E)

theorem cut_spacing (hd : 0 < d) (h : 0 < base (refSum n) m)
    (E : Finset ℕ) (u : ℝ) (i j : ℤ) (l : i < j) :
    1 ≤ ((d:ℝ)*base (refSum n) m/2^(kept E m))*
      (offset E (refSum n) (endpoint n d u j) m/base (refSum n) m -
       offset E (refSum n) (endpoint n d u i) m/base (refSum n) m) := by
  have a : (1:ℝ) ≤ (j:ℝ)-i := by exact_mod_cast (show (1:ℤ) ≤ j-i by omega)
  apply le_trans a
  apply le_of_eq
  rw [offset,offset,expand_walk E,expand_walk E,endpoint,endpoint]
  field_simp
  ring

theorem cut_bound (hd : 0 < d) (h : 1/4 ≤ base (refSum n) n)
    (hm : m ≤ n) (he : E ⊆ range m) (u : ℝ) :
    ∑ A ∈ targets n d u m E, weight (refSum n) A ≤
    weight (refSum n) E * (1 + 4*((d:ℝ)*base (refSum n) m/2^(kept E m))) := by
  have high : 0 < base (refSum n) n := by linarith only [h]
  have pos := base_pos high hm
  have sub (A : Finset ℕ) (e : A ∈ targets n d u m E) : A ∈ lattice n d u :=
    (mem_filter.mp e).1
  have sub' (A : Finset ℕ) (e : A ∈ lattice n d u) : A ⊆ range n :=
    mem_powerset.mp (mem_filter.mp e).1
  obtain ⟨D,l⟩ := majorize_sum (targets n d u m E) (weight (refSum n))
    (fun a A => share (refSum n) (endpoint n d u a) A n)
    (fun _ e => (weight_pos high (sub' _ (sub _ e))).le)
    (fun _ _ => psi_pos _) (fun _ e => lattice_cover hd h (sub _ e))
  let s := fun a : ℤ => offset E (refSum n) (endpoint n d u a) m/base (refSum n) m
  have f := finite_grid (by positivity : 0 < (d:ℝ)*base (refSum n) m/2^(kept E m))
    s (cut_spacing hd pos E u) D
  apply l.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left f (weight_pos pos he).le)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  apply le_trans _ (old_branch high hm he (endpoint n d u a))
  apply sum_le_sum_of_subset_of_nonneg
  · intro A e
    exact mem_filter.mpr ⟨mem_powerset.mpr (sub' _ (sub _ e)),(mem_filter.mp e).2⟩
  · intro A e _
    exact mul_nonneg (weight_pos high (mem_powerset.mp (mem_filter.mp e).1)).le (psi_pos _)

end Limit251
#print axioms Limit251.cut_spacing
#print axioms Limit251.cut_bound
