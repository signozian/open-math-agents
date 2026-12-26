import Amplification

/-!
An odd multiplier cannot split a common residual at a fixed number
of kept labels. Recover one shifted grid with only the power of two
in the denominator, even before summing over the orders.
-/
noncomputable section
namespace Limit251
open Finset Remote251 Erase251 Zero251
open Classical

variable {m n d v j : ℕ} {A E : Finset ℕ} {a b : ℤ} {z : ℝ}

def marker (D : ℕ) (E : Finset ℕ) (m : ℕ) (a : ℤ) : ℤ :=
  2^(kept E m)*a - D*(closed E m:ℤ)

theorem same_marker (u : |(a:ℝ)-z| < 1/2) (w : |(b:ℝ)-z| < 1/2) : a = b := by
  by_contra ne
  have p : (1:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  apply p.not_gt
  rw [abs_lt]
  have l := abs_lt.mp u
  have r := abs_lt.mp w
  constructor <;> linarith only [l,r]

theorem odd_cancel (hd : Odd d) {w : ℤ}
    (eq : (d:ℤ)*((2:ℤ)^v*w) = (2:ℤ)^j * b) : (2:ℤ)^j ∣ (2:ℤ)^v*w := by
  have c : IsCoprime (2:ℤ) (d:ℤ) := by
    exact_mod_cast (Nat.coprime_two_left.mpr hd).isCoprime
  exact c.pow_left.dvd_of_dvd_mul_left ⟨b,eq⟩

theorem below_cut (le : m ≤ 2*n) (sub : A ⊆ range m) :
    (2:ℝ)^(kept A m)*truncated A (2*n) =
      closed A m + T m - T (2*n)*radius (2*n-m) := by
  linarith only [trunc_identity le sub,normalized_word A m]

theorem collapse (hd : Odd d) (le : m ≤ 2*n)
    (s : A ⊆ range m) (r : E ⊆ range m) (k : kept A m = kept E m)
    (eq : marker (d*2^v) A m a = marker (d*2^v) E m b) :
    ∃ z : ℤ, (2:ℝ)^v*truncated A (2*n) = z + (2:ℝ)^v*truncated E (2*n) := by
  unfold marker at eq
  rw [k] at eq
  push_cast at eq
  have v₁ : (d:ℤ)*((2:ℤ)^v*((closed A m:ℤ)-closed E m)) =
      (2:ℤ)^(kept E m) * (a-b) := by linarith only [eq]
  obtain ⟨z,hz⟩ := odd_cancel hd v₁
  have v₂ : (2:ℝ)^v*((closed A m:ℝ)-closed E m) = 2^(kept E m)*(z:ℝ) := by
    exact_mod_cast hz
  have t := below_cut le s
  rw [k] at t
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(kept E m) ≠ 0)
  linarith only [v₂,congrArg (fun x : ℝ => 2^v*x) t,
    congrArg (fun x : ℝ => 2^v*x) (below_cut le r)]

theorem shift_family (hd : Odd d) (le : m ≤ n) {F : Finset (Finset ℕ)}
    (inside : ∀ A ∈ F, A ⊆ range m) (same : ∀ A ∈ F, kept A m = j)
    (close : ∀ A ∈ F, ∃ a : ℤ, |(marker (d*2^v) A m a:ℝ)-z| < 1/2) :
    ∃ t : ℝ, F ⊆ lattice n (2^v) t := by
  rcases F.eq_empty_or_nonempty with e|⟨E,hE⟩
  · exact ⟨0,by rw [e]; exact empty_subset _⟩
  obtain ⟨b,hb⟩ := close E hE
  refine ⟨(2:ℝ)^v*truncated E (2*n),?_⟩
  intro A hA
  obtain ⟨a,ha⟩ := close A hA
  obtain ⟨c,hc⟩ := collapse hd (by omega : m ≤ 2*n) (inside A hA) (inside E hE)
    ((same A hA).trans (same E hE).symm) (same_marker ha hb)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((inside A hA).trans (range_mono le)),c,?_⟩
  push_cast
  rw [hc,sub_self,abs_zero]
  exact div_nonneg (radius_pos _).le (by norm_num)

end Limit251
#print axioms Limit251.odd_cancel
#print axioms Limit251.collapse
#print axioms Limit251.shift_family
