import PrimeBitmap

/-!
Evaluate the number and the Horner word of all set bit positions.
The second half contributes a translation depending only on its
count and the length of the first half.
-/
noncomputable section
namespace Principal251
open Finset
open Classical

def mergeWords (width : ℕ) (l r : ℕ × ℕ) : ℕ × ℕ :=
  (l.1+r.1,l.2*2^r.1+r.2+width*(2^r.1-1))

def foldBits : ℕ → ℕ → ℕ × ℕ
  | 0,a => (a,0)
  | n+1,a => mergeWords (2^n) (foldBits n (a%(2^(2^n)))) (foldBits n (a/(2^(2^n))))

def pack (n a b : ℕ) := a+2^(2^n)*b

variable {n a b : ℕ} {x y z : ℕ × ℕ}

theorem merge_eval (l : a < 2^(2^n)) (v : foldBits n a = x) (w : foldBits n b = y)
    (e : mergeWords (2^n) x y = z) : foldBits (n+1) (pack n a b) = z := by
  rw [foldBits,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,zero_add,v,w,e]

def Marks (base width a : ℕ) : Prop :=
  a < 2^width ∧ ∀ i < width, a.testBit i = true ↔ Nat.Prime (base+i)

theorem Marks.low {base w : ℕ} (s : Marks base (w+w) a) :
    Marks base w (a%2^w) := by
  refine ⟨Nat.mod_lt _ (by positivity),?_⟩
  intro i h
  simpa only [Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and] using s.2 i (by omega)

theorem Marks.high {base w : ℕ} (s : Marks base (w+w) a) :
    Marks (base+w) w (a/2^w) := by
  constructor
  · rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact s.1
  intro i h
  rw [← Nat.testBit_add,s.2 (i+w) (by omega),add_comm i w,add_assoc]

theorem marked_sieve {N s : ℕ} (u : N ≤ (s+2)^2) :
    Marks 0 N (candidates N s) := by
  refine ⟨?_,fun i t => by rw [zero_add];exact candidate_bit t u⟩
  unfold candidates
  exact Nat.xor_lt_two_pow (by have := (by positivity : 0 < 2^N);omega) (Nat.mod_lt _ (by positivity))

end Principal251
#print axioms Principal251.merge_eval
#print axioms Principal251.Marks.low
#print axioms Principal251.Marks.high
#print axioms Principal251.marked_sieve
