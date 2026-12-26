import ModularFiber

/-!
Changing the origin, joining blocks and removing initial or terminal
symbols. The error budget is measured in integer numerator units.
-/
namespace Info251

variable {x y : ℕ → ℤ} {m d H K i j : ℕ} {u : ℤ}

theorem Gate.weaken (h : Gate x m d H) (w : H ≤ K) : Gate x m d K := by
  obtain ⟨q,b⟩ := h
  exact ⟨q,b.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast w) (by positivity))⟩

theorem Gate.copy (h : Gate x m d H) (e : ∀ j < m, x j = y j) : Gate y m d H := by
  unfold Gate at *
  rwa [← agree_prefix e]

theorem Gate.translate (h : Gate x m d H) (hu : |u| ≤ K) :
    Gate (fun j => x j - u) m d (H+K) := by
  obtain ⟨q,b⟩ := h
  refine ⟨q-d*u, ?_⟩
  rw [horner_shift,show (d:ℤ)*(horner x m - (2^m-1)*u) - 2^m*(q-d*u) =
        (d*horner x m-2^m*q) + d*u by ring,Nat.cast_add,mul_add]
  apply le_trans (abs_add_le ..)
  refine add_le_add b ?_
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem horner_join (x : ℕ → ℤ) (i j : ℕ) :
    horner x (i+j) = 2^j*horner x i + horner (fun k => x (i+k)) j := by
  induction j with
  | zero => simp [horner]
  | succ j ih =>
    rw [← Nat.add_assoc,horner,ih,pow_succ]
    simp only [horner]
    ring

theorem Gate.suffix (h : Gate x (i+j) d H) :
    Gate (fun k => x (i+k)) j d H := by
  obtain ⟨q,b⟩ := h
  refine ⟨2^i*q - d * horner x i, ?_⟩
  rw [horner_join,pow_add] at b
  convert b using 2
  ring

theorem horner_box (l : ∀ k < j, |x k| ≤ K) :
    |horner x j| ≤ (2^j-1)*(K:ℤ) := by
  induction j with
  | zero => simp [horner]
  | succ j ih =>
    rw [horner,pow_succ]
    apply le_trans (abs_add_le ..)
    rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    linarith only [ih (fun k hk => l k (by omega)),l j (by omega)]

theorem Gate.prefix (h : Gate x (i+j) d H)
    (rest : ∀ k < j, |x (i+k)| ≤ H) : Gate x i d H := by
  obtain ⟨q,b⟩ := h
  refine ⟨q, ?_⟩
  have box := horner_box (x:=fun k => x (i+k)) rest
  have z := abs_le.mp box
  have l := mul_le_mul_of_nonneg_left z.1 (Int.natCast_nonneg d)
  have r := mul_le_mul_of_nonneg_left z.2 (Int.natCast_nonneg d)
  rw [horner_join,pow_add] at b
  have t := abs_le.mp b
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ)<2^j)
  rw [← abs_of_pos (by positivity : (0:ℤ)<2^j),← abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^j)]
  exact abs_le.mpr ⟨by linarith only [t.1,r],by linarith only [t.2,l]⟩

end Info251
#print axioms Info251.Gate.translate
#print axioms Info251.Gate.suffix
#print axioms Info251.Gate.prefix
