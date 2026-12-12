import FormalConjectures.ErdosProblems.«251»

/-!
Binary extraction from paired, ordered offsets with arbitrary disclosed
integer corrections. The origin of the window may be any integer.
After its first bit is disclosed, the retained row is recovered uniquely.
-/

noncomputable section
namespace Paired251

def word (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 2 * word x n + x n

def code (Y : ℝ) (s r : ℕ) : ℤ := ⌊(2:ℝ)^r * Int.fract ((2:ℝ)^s * Y)⌋

def Aligned (x y : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ i < r, x i ≡ y i [ZMOD 2] ∧ (x i ≡ y i [ZMOD 4] → x i = y i)

theorem code_eq (Y a z : ℝ) (v k : ℤ) (s r : ℕ) (x : ℕ → ℤ)
    (start : (2:ℝ)^s * Y = k+a)
    (advance : (2:ℝ)^r * (a-v) = word x r + z) :
    code Y s r ≡ word x r + ⌊z⌋ [ZMOD 2^r] := by
  let c : ℤ := k + v - ⌊(2:ℝ)^s*Y⌋
  have eq : (2:ℝ)^r * Int.fract ((2:ℝ)^s * Y) =
      (((2^r*c+word x r:ℤ)):ℝ)+z := by
    unfold c
    push_cast
    linear_combination (2:ℝ)^r * (Int.floor_add_fract ((2:ℝ)^s*Y)) +
      (2:ℝ)^r * start + advance
  rw [code,eq,Int.floor_intCast_add,add_assoc]
  exact ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ((2:ℤ)^r) c)).add
    (Int.ModEq.refl _)).trans (by rw [zero_add])

/-- Branches may use different pairs after different suffixes.
Only the last coordinate at which two rows differ must flip modulo four. -/
def Tree (x y : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ i < r, x i ≡ y i [ZMOD 2] ∧
    ((∀ j, i < j → j < r → x j = y j) → x i ≡ y i [ZMOD 4] → x i = y i)

theorem extracted (x y : ℕ → ℤ) (r : ℕ) (pair : Tree x y r)
    (same : word x r ≡ word y r [ZMOD 2^r]) :
    ∀ i, 0 < i → i < r → x i = y i := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases zero : r=0
    · omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have low : word x r ≡ word y r [ZMOD 2] := by
      have u := (pair j (by omega)).1
      rw [hj,word,word]
      exact ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (2:ℤ) (word x j))).add u).trans
        ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (2:ℤ) (word y j))).add
        (Int.ModEq.refl _)).symm
    rw [word,word,pow_succ'] at same
    have last : x r = y r := by
      have four : (4:ℤ) ∣ 2*2^r := by
        rw [hj,pow_succ]
        exact ⟨2^j,by ring⟩
      have mod4 := Int.ModEq.of_dvd four same
      have eq : 2*word x r ≡ 2*word y r [ZMOD 4] :=
        Int.ModEq.mul_left' (c:=2) low
      apply (pair r (by omega)).2 (by intro j a b; omega)
      have out := mod4.sub eq
      simpa only [add_sub_cancel_left] using out
    rw [last] at same
    have cut := Int.ModEq.mul_left_cancel' (by norm_num : (2:ℤ)≠0)
      (Int.ModEq.add_right_cancel' _ same)
    have before : Tree x y r := by
      intro i hi
      obtain ⟨eq,ok⟩ := pair i (by omega)
      refine ⟨eq,fun all => ok ?_⟩
      intro v a c
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ c) with b|b
      · exact all v a b
      · rwa [b]
    intro i hi hir
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hir) with h|h
    · exact ih before cut i hi h
    · rwa [h]

theorem recover (x y a : ℕ → ℤ) (r : ℕ) (pair : Aligned x y r)
    (same : word (fun i => x i+a i) r ≡ word (fun i => y i+a i) r [ZMOD 2^r])
    (first : x 0 = y 0) : ∀ i < r, x i = y i := by
  have joined : Tree (fun i => x i+a i) (fun i => y i+a i) r := by
    intro i hi
    have r0 := pair i hi
    exact ⟨r0.1.add (Int.ModEq.refl _),fun _ h =>
      congrArg (fun z => z+a i) (r0.2 (Int.ModEq.add_right_cancel' (a i) h))⟩
  intro i hi
  by_cases z : i=0
  · rwa [z]
  exact add_right_cancel (extracted _ _ _ joined same i (by omega) hi)

#print axioms Paired251.code_eq
#print axioms Paired251.extracted
#print axioms Paired251.recover
end Paired251
