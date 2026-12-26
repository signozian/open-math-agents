import GateSeparation

/-!
An accepted word can be cropped on either side while keeping the same
numerator budget, provided every letter is in the indicated box.
-/
namespace Info251

def slice (x : ℕ → ℤ) (a : ℕ) (u : ℤ) (j : ℕ) := x (a+j) - u

def Checked (x : ℕ → ℤ) (a m d H : ℕ) (u : ℤ) : Prop :=
  (∀ k < m, |slice x a u k| ≤ H) ∧ Gate (slice x a u) m d H

variable {x : ℕ → ℤ} {a b i j m d H : ℕ} {u v : ℤ}

theorem Checked.crop (h : Checked x a m d H u) (a₀ : a ≤ b)
    (a₁ : b+j ≤ a+m) : Checked x b j d H u := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a₀
  have e : m = s+(j+(m-(s+j))) := by omega
  have h₁ : Gate (slice x a u) (s+(j+(m-(s+j)))) d H := e ▸ h.2
  have h₂ : Gate (slice x (a+s) u) (j+(m-(s+j))) d H := by
    refine h₁.suffix.copy ?_
    intro k _
    simp [slice,Nat.add_assoc]
  have bound (k : ℕ) (hk : k < j+(m-(s+j))) : |slice x (a+s) u k| ≤ H := by
    simpa only [slice,Nat.add_assoc] using h.1 (s+k) (by omega)
  exact ⟨fun k hk => bound k (by omega),h₂.prefix (fun k hk => bound _ (by omega))⟩

theorem Checked.recenter (h : Checked x a m d H u) (hv : |v-u| ≤ H) :
    Checked x a m d (H+H) v := by
  have id (k : ℕ) : slice x a u k - (v-u) = slice x a v k := by
    unfold slice
    ring
  refine ⟨?_,(h.2.translate hv).copy (fun k _ => id k)⟩
  intro k hk
  rw [← id,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (h.1 k hk) hv)

theorem slice_placed (x : ℕ → ℤ) (a i : ℕ) (u v : ℤ) :
    slice (placed x (a+i) u) a v = placed (slice x a v) i (u-v) := by
  funext k
  rcases lt_trichotomy k i with l|rfl|l
  · simp [placed,slice,l]
  · simp [placed,slice]
  · simp [placed,slice,l.not_gt,l.ne',show a+k-1 = a+(k-1) by omega]

end Info251
#print axioms Info251.Checked.crop
#print axioms Info251.Checked.recenter
#print axioms Info251.slice_placed
