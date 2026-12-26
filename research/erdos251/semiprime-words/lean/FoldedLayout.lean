import PivotDigit

/-!
A less restrictive option for checking individual examples. Only one
divisibility is needed for the whole block. The analytic construction
uses the stronger, position by position condition in Layout.
-/
noncomputable section
namespace Semi251

def fold (a : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*fold a n j + a (n+j)

theorem fold_eq {a : ℕ → ℕ} (ha : Below a) (n b : ℕ) :
    2^b * value a n = value a (n+b) + fold a n b := by
  induction b with
  | zero => simp [fold]
  | succ b ih =>
    rw [← Nat.add_assoc,advance ha,fold,pow_succ]
    push_cast
    linear_combination 2*ih

theorem folded_read {a : ℕ → ℕ} (ha : Below a) (n r h b c : ℕ)
    (P : ℝ) (bands : Bands a (n+b) P)
    (code : 2^b ∣ fold a n b + c)
    (centre : 2^r * (P-c) = 2^b * ((h:ℝ)+1/2))
    (budget : 4 * 2^r * bands.error ≤ 2^b) : Inner (value a 0) n r h := by
  obtain ⟨z,hz⟩ := shift_integer ha n
  obtain ⟨d,hd⟩ := code
  have e := congrArg (fun m : ℕ => (m:ℝ)) hd
  push_cast at e
  refine ⟨z+d,interval _ (value a (n+b)) P b c n r h _ ?_ centre ?_⟩
  · rw [Int.cast_add,← sub_sub,hz]
    push_cast
    linear_combination fold_eq ha n b + e
  · exact (mul_le_mul_of_nonneg_left (bands.bound ha) (by positivity)).trans budget

end Semi251
#print axioms Semi251.folded_read
