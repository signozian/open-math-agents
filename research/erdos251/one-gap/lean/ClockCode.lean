import FormalConjectures.ErdosProblems.«251»

/-!
Binary positions of unequal widths. The code-to-residue identity includes
the complete continuation after a constant-width run. The two-lift lemma
and the backward congruence explain the treatment of parity.
-/

noncomputable section
namespace Clock251
open Finset

def index (w : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, w i
def series (p w : ℕ → ℕ) : ℝ := ∑' i : ℕ, (p i:ℝ) / 2^(index w (i+1))

def pre (p w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^(w i)*pre p w i + p i

def tail (p w : ℕ → ℕ) (n : ℕ) : ℝ :=
  2^(index w n)*series p w - pre p w n

def V (p w : ℕ → ℕ) (b n : ℕ) := ((b:ℝ)-1)*tail p w n-p n
def gaps (p : ℕ → ℕ) (n i : ℕ) := p (n+i+1) - p (n+i)
def fold (b : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => b*fold b g i+g i

def coded (p w : ℕ → ℕ) (b n m : ℕ) : ℝ :=
  (b:ℝ)^m * Int.fract ((2:ℝ)^(index w n)*series p w)
def digit (p w : ℕ → ℕ) (b n m : ℕ) : ℤ := ⌊coded p w b n m⌋

theorem advance (p w : ℕ → ℕ) (n : ℕ) :
    tail p w (n+1) = (2:ℝ)^(w n) * tail p w n - p n := by
  unfold tail index
  rw [sum_range_succ,pre,pow_add]
  push_cast
  ring

theorem horner (p w : ℕ → ℕ) (b n m : ℕ) (hp : Monotone p)
    (run : ∀ i < m, 2^(w (n+i)) = b) :
    (b:ℝ)^m*V p w b n = fold b (gaps p n) m + V p w b (n+m) := by
  induction m with
  | zero => simp [fold]
  | succ m ih =>
    have radix : (2:ℝ)^(w (n+m)) = b := by exact_mod_cast run m (by omega)
    rw [pow_succ',mul_assoc,ih (fun i hi => run i (by omega)),fold,
      ← Nat.add_assoc n m 1,gaps]
    unfold V
    rw [advance,radix,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (hp (Nat.le_succ (n+m)))]
    ring

theorem floor_transfer (A B W : ℤ) (x v : ℝ) (h : (W:ℝ)+v = A + B*x) :
    W = A + B*⌊x⌋ + ⌊(B:ℝ)*Int.fract x⌋ - ⌊v⌋ := by
  have eq : (W:ℝ)+v = ((A+B*⌊x⌋:ℤ):ℝ) + (B:ℝ)*Int.fract x := by
    rw [h]
    push_cast
    linear_combination -(B:ℝ)*Int.floor_add_fract x
  have a := congrArg (fun y : ℝ => ⌊y⌋) eq
  rw [Int.floor_intCast_add,Int.floor_intCast_add] at a
  omega

theorem residue (p w : ℕ → ℕ) (b n m : ℕ) (hp : Monotone p)
    (run : ∀ i < m, 2^(w (n+i)) = b) :
    ∃ z : ℤ, (fold b (gaps p n) m:ℤ) =
      (b:ℤ)^m*z+((b:ℤ)-1)*digit p w b n m+
      ⌊((b:ℝ)-1)*Int.fract (coded p w b n m)⌋ - ⌊V p w b (n+m)⌋ := by
  let z : ℤ := ((b:ℤ)-1)*⌊tail p w n⌋-p n
  have fractTail :
      Int.fract ((2:ℝ)^(index w n)*series p w) = Int.fract (tail p w n) := by
    rw [tail,← Int.cast_natCast,Int.fract_sub_intCast]
  have code : coded p w b n m = (b:ℝ)^m*Int.fract (tail p w n) := by
    rw [coded,fractTail]
  have id : ((fold b (gaps p n) m:ℤ):ℝ)+ V p w b (n+m) =
      (((b:ℤ)^m*z:ℤ):ℝ) + (((b:ℤ)-1:ℤ):ℝ)*coded p w b n m := by
    rw [code]
    unfold z
    push_cast
    rw [← horner p w b n m hp run,V]
    linear_combination -((b:ℝ)^m*((b:ℝ)-1))*Int.floor_add_fract (tail p w n)
  refine ⟨z,?_⟩
  have out := floor_transfer _ _ _ _ _ id
  push_cast at out
  exact out

theorem lift (Q u v : ℕ) (h : 2*u ≡ 2*v [MOD 2*Q]) :
    u % (2*Q) = v % Q ∨ u % (2*Q) = v % Q + Q := by
  have eq : u ≡ v [MOD Q] := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ (0:ℕ)) h
  by_cases zero : Q=0
  · simp [Nat.ModEq,zero] at eq
    simp [zero,eq]
  have ea : (u % (2*Q)) % Q = v % Q := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Q 2)]
    exact eq
  have bound := Nat.mod_lt u (show 0 < 2*Q by omega)
  rcases lt_or_ge (u % (2*Q)) Q with hq|hq
  · left
    rwa [Nat.mod_eq_of_lt hq] at ea
  · right
    rw [Nat.mod_eq_sub_mod hq,Nat.mod_eq_of_lt (by omega)] at ea
    omega

theorem backward (b : ℕ) (hb : 0 < b) (g f : ℕ → ℕ) (i m : ℕ)
    (hi : i < m) (suffix : ∀ j, i < j → j < m → g j = f j)
    (same : fold b g m ≡ fold b f m [MOD b^m]) :
    2*g i ≡ 2*f i [MOD 2*b] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fold,fold,pow_succ'] at same
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · rw [suffix m lt (by omega)] at same
      exact ih lt (fun j a c => suffix j a (by omega))
        (Nat.ModEq.mul_left_cancel' hb.ne' (Nat.ModEq.add_right_cancel' _ same))
    · subst m
      have low := Nat.ModEq.of_dvd (dvd_mul_right b (b^i)) same
      apply Nat.ModEq.mul_left' 2
      simpa only [Nat.ModEq,Nat.mul_add_mod] using low

#print axioms Clock251.horner
#print axioms Clock251.residue
#print axioms Clock251.lift
#print axioms Clock251.backward
end Clock251
