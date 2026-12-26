import WindowCrop

/-!
An external symbol is tested only against the nearest a labels on
the left and b on the right. Two accepted external symbols must have
separated ranks. No assumption on the generation of the list is used.
-/
namespace Info251

def Accepted (x : ℕ → ℤ) (a b d H i : ℕ) (u : ℤ) : Prop :=
  Fits x i u ∧ a ≤ i ∧ Checked (placed x i u) (i-a) (a+1+b) d H u

variable {x : ℕ → ℤ} {a b d H i j k m s w : ℕ} {u v : ℤ}

theorem Fits.relative (h : Fits x (s+k) u) (v : ℤ) :
    Fits (slice x s v) k (u-v) := by
  refine ⟨sub_lt_sub_right h.1 _,?_⟩
  intro r hr
  exact sub_lt_sub_right (h.2 _ (Nat.add_lt_add_left hr _)) _

theorem recentered_insert (h : Checked (placed x (s+k) u) s m d H u)
    (pos : 0 < k) (length : 0 < m) :
    let y := placed (slice x s (x s)) k (u-x s)
    (∀ l < m, |y l| ≤ (↑(H+H:ℕ):ℤ)) ∧ Gate y m d (H+H) := by
  have h₀ : |x s-u| ≤ H := by
    simpa [slice,placed,pos] using h.1 0 length
  have h₁ := h.recenter h₀
  unfold Checked at h₁
  rw [slice_placed] at h₁
  exact h₁

theorem insertion_spacing (inc : StrictMono x) (hd : 0 < d)
    (one : Accepted x a b d H i u) (two : Accepted x a b d H j v)
    (rank : i ≤ j) (tie : i = j → u < v)
    (margin : w < a) (left : 4*d*H < 2^(a-w)) (right : 4*H < 2^b) :
    i+w < j := by
  by_contra! close
  obtain ⟨fa,ai,za⟩ := one
  obtain ⟨fb,aj,zb⟩ := two
  let s := j-a
  let k := i-s
  have si : s+k=i := by unfold s k; omega
  have sj : s+a=j := by unfold s; omega
  have ka : k ≤ a := by omega
  have kp : 0 < k := by unfold k s; omega
  have p : Checked (placed x (s+k) u) s (k+1+b) d H u := by
    rw [si]
    exact za.crop (by unfold s; omega) (by omega)
  have q : Checked (placed x (s+a) v) s (k+1+b) d H v := by
    rw [sj]
    exact zb.crop (le_refl _) (by omega)
  rw [← si] at fa
  rw [← sj] at fb
  obtain ⟨h₀,h₁,h₂⟩ := ordered_insert (x:=slice x s (x s))
    (fun _ _ lt => sub_lt_sub_right (inc (Nat.add_lt_add_left lt s)) _)
    (fa.relative _) (fb.relative _) ka (fun he => sub_lt_sub_right (tie (by omega)) _)
  obtain ⟨l,h⟩ := recentered_insert p kp (by omega)
  obtain ⟨r,g⟩ := recentered_insert q (by omega) (by omega)
  have lg : 2*d*(H+H) < 2^k := by
    rw [show 2*d*(H+H) = 4*d*H by ring]
    exact left.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact disjoint_gate hd lg (by omega) h₀ h₁ h₂ l r h g

end Info251
#print axioms Info251.Fits.relative
#print axioms Info251.recentered_insert
#print axioms Info251.insertion_spacing
