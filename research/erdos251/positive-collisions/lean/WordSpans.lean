import PrimeTrail

/-!
Join two checked prime runs using just the missing boundary gap.
The summaries retain both endpoints and the full integer word.
-/
noncomputable section
namespace Collision251
open Remote251

theorem word_split (i k l : ℕ) :
    word i (k+l)=2^l*word i k + word (i+k) l := by
  induction l with
  | zero => simp [word,Info251.horner]
  | succ l ih =>
    rw [← Nat.add_assoc,append_word,ih,append_word,Nat.add_assoc i k l,pow_succ]
    ring

structure Span (a b k w : ℕ) : Prop where
  prime : a.Prime
  result : ∀ i, p i=a → p (i+k)=b ∧ word i (k+1)=w

theorem Trail.span {a b k w : ℕ} {xs : List ℕ}
    (g : Trail a xs) (len : xs.length=k+1)
    (last : xs[k]?=some b) (hw : readList xs=w) : Span a b k w := by
  refine ⟨g.prime,fun i t => ?_⟩
  have r := g.covers _ t
  rw [len] at r
  constructor
  · rw [← r,sample,List.getElem?_map,List.getElem?_range (Nat.lt_succ_self _)] at last
    simpa using last
  · rw [← read_sample,r,hw]

theorem Span.join {a b c d k l w v : ℕ}
    (x : Span a b k w) (y : Span c d l v)
    (ds : List ℕ) (size : b+1+ds.length=c) (h : sieve (b+1) ds=true) :
    Span a d (k+1+l) (2^(l+1)*w+v) := by
  refine ⟨x.prime,fun i t => ?_⟩
  obtain ⟨e,g⟩ := x.result i t
  have s := next_prime e y.prime ds size h
  rw [Nat.add_assoc i k 1] at s
  obtain ⟨u,r⟩ := y.result _ s
  rw [Nat.add_assoc] at u
  refine ⟨u,?_⟩
  rw [Nat.add_assoc (k+1) l 1, word_split,g,r]
  push_cast
  rfl

end Collision251
#print axioms Collision251.word_split
#print axioms Collision251.Trail.span
#print axioms Collision251.Span.join
