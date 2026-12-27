import PrimeIntervalTest

/-!
Connect an explicit list of labels to the arithmetic of an observed
window. The statement identifying the actual consecutive primes is
kept separate from evaluating the integer operations on that list.
-/
noncomputable section
namespace Collision251
open Remote251

def readList (xs : List ℕ) := xs.foldl (fun z p => 2*z+p) 0

def sample (i b : ℕ) := (List.range b).map (fun j => p (i+j))

def atBits (xs : List ℕ) (b : ℕ) : ℤ := readList (xs.take b)

theorem read_sample (i b : ℕ) : (readList (sample i b):ℤ) = word i b := by
  unfold sample readList
  induction b with
  | zero => simp [word,Info251.horner]
  | succ b ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,append_word]
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
    push_cast
    rw [ih]

theorem prefix_sample {i b k : ℕ} {xs : List ℕ} (e : sample i b = xs) (h : k ≤ b) :
    word i k = atBits xs k := by
  rw [← e,← read_sample,atBits,sample,sample,← List.map_take,List.take_range,min_eq_left h]

def tableValue (xs ys : List ℕ) (k : ℕ) :=
  (atBits xs (k+1)-2*atBits ys k) % (2:ℤ)^(k+1)

def tableDistance (xs ys : List ℕ) (k : ℕ) :=
  (atBits xs k-atBits ys k) % (2:ℤ)^k

theorem table_residue {i j b k : ℕ} {xs ys : List ℕ}
    (a : sample i b=xs) (c : sample j b=ys) (s : k+1 ≤ b) :
    residue i j k = tableValue xs ys k := by
  rw [residue,angled,prefix_sample a s,prefix_sample c (show k ≤ b by omega),tableValue]

theorem table_distance {i j b n : ℕ} {xs ys : List ℕ}
    (a : sample i b=xs) (c : sample j b=ys) (s : width n ≤ b) :
    distance n i j = tableDistance xs ys (width n) := by
  rw [distance,prefix_sample a s,prefix_sample c s,tableDistance]

end Collision251
#print axioms Collision251.read_sample
#print axioms Collision251.prefix_sample
#print axioms Collision251.table_residue
#print axioms Collision251.table_distance
