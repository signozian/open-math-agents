import IntegerSpacing
import SeparatedPower

/-!
Three spacings for the same finite family. A common odd part
improves the Farey spacing. The same propagated value and clock
give a further gain equal to the odd part itself.
-/
noncomputable section
namespace Average251
open Finset Remote251 Erase251 Zero251 Limit251
open Classical

def onList (n : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, A ⊆ range n

def Ceiling (n k : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, first n A ≤ 2^k

def Unison (n : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, ∀ E ∈ F, core n A = core n E

variable {n k i j l : ℕ} {F : Finset (Finset ℕ)} {A E : Finset ℕ}

theorem fits_image (s : onList n F) : Fits n F (F.image (aim n)) :=
  fun A h => ⟨s A h,_,mem_image_of_mem _ h,close_aim n A⟩

theorem farey_apart (b : Ceiling n k F) : apart (F.image (aim n)) (2^(2*k)) := by
  intro x hx y hy lt
  obtain ⟨A,a,rfl⟩ := mem_image.mp hx
  obtain ⟨E,e,rfl⟩ := mem_image.mp hy
  apply (combined_clear (aim_cleared n A) (aim_cleared n E)).far
    (Nat.mul_pos (first_pos _ _) (first_pos _ _)) _ lt
  rw [two_mul,pow_add]
  exact_mod_cast Nat.mul_le_mul (b A a) (b E e)

theorem common_step (h : core n A = core n E) :
    clears (2^max (twos n A) (twos n E)*core n A) (aim n E-aim n A) := by
  apply clears.sub
  · apply (aim_cleared _ _).scale
    rw [(core_spec n E).2,← h]
    exact mul_dvd_mul_right (pow_dvd_pow 2 (le_max_right _ _)) _
  · apply (aim_cleared _ _).scale
    rw [(core_spec n A).2]
    exact mul_dvd_mul_right (pow_dvd_pow 2 (le_max_left _ _)) _

theorem common_small (h : core n A = core n E)
    (a : first n A ≤ 2^k) (b : first n E ≤ 2^k) :
    2^max (twos n A) (twos n E)*core n A ≤ 2^k := by
  rw [(core_spec n A).2] at a
  rw [(core_spec n E).2,← h] at b
  rcases max_choice (twos n A) (twos n E) with e|e
  · rwa [e]
  · rwa [e]

theorem same_apart (b : Ceiling n k F) (u : Unison n F) :
    apart (F.image (aim n)) (2^k) := by
  intro x hx y hy lt
  obtain ⟨A,a,rfl⟩ := mem_image.mp hx
  obtain ⟨E,e,rfl⟩ := mem_image.mp hy
  have h := u A a E e
  have c := core_pos n A
  apply (common_step h).far (by positivity) _ lt
  exact_mod_cast common_small h (b A a) (b E e)

theorem dyadic_gap (s : node n A i = node n E i) (r : kept A i = kept E i) :
    clears (2^(kept A i)) (aim n E-aim n A) := by
  rw [node,node,expand_walk,expand_walk,← r] at s
  refine ⟨(closed E i:ℤ)-closed A i,?_⟩
  push_cast
  linarith only [s]

theorem narrow_apart (b : Ceiling n k F)
    (u : ∀ A ∈ F, 2^l ≤ core n A)
    (a : ∀ A ∈ F, ∀ E ∈ F, node n A i = node n E i ∧ kept A i = kept E i) :
    apart (F.image (aim n)) (2^(k-l)) := by
  intro x hx y hy lt
  obtain ⟨A,v,rfl⟩ := mem_image.mp hx
  obtain ⟨E,w,rfl⟩ := mem_image.mp hy
  obtain ⟨s,r⟩ := a A v E w
  have h := same_core s
  have d := clean_power (core_spec n A).1 (common_step h) (dyadic_gap s r)
  apply d.far (by positivity) _ lt
  have z := (Nat.mul_le_mul_left (2^max (twos n A) (twos n E)) (u A v)).trans
    (common_small h (b A v) (b E w))
  rw [← pow_add] at z
  have c : max (twos n A) (twos n E) + l ≤ k := by
    by_contra! gt
    exact z.not_gt (Nat.pow_lt_pow_right (by decide) gt)
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
    (show max (twos n A) (twos n E) ≤ k-l by omega)

end Average251
#print axioms Average251.farey_apart
#print axioms Average251.same_apart
#print axioms Average251.narrow_apart
