import WordExit

/-!
Prime positions are measured from a common pivot H. The block at the
earlier scale fixes the residue. All remaining primes up to the pivot
are inside a much shorter interval, even if some groups have few hits.
-/
noncomputable section
namespace Window251
open Remote251

def unitSize (b r : ℕ) := 2^(b-(r+2))
def centre (b r h : ℕ) := (4*h+2)*unitSize b r

structure Pivot (n b r h H t : ℕ) : Prop where
  room : r+2 ≤ b
  range : h < 2^r
  positive : centre b r h ≤ H
  block : ∀ i < b, p (n+i) ≡ H-centre b r h [MOD 2^b]
  near : H ≤ p (n+b)+unitSize b r
  last : p (n+b+t) ≤ H

theorem pivot_words {n b r h H t : ℕ} (piv : Pivot n b r h H t) :
    ∀ j ≤ t, Guard n (b+j) r h := by
  let c := p (n+b) - (H-centre b r h)
  have he := piv.positive
  have hn := piv.near
  have hs := piv.last
  have inc : p (n+b) ≤ p (n+b+t) := p_strictMono.monotone (by omega)
  have decomp : centre b r h = (4*h+1)*unitSize b r + unitSize b r := by
    unfold centre
    ring
  have upper : (4*h+3)*unitSize b r = centre b r h + unitSize b r := by
    unfold centre
    ring
  apply all_extensions n b r h (H-centre b r h) c t piv.room piv.range piv.block
  · have eq : H-centre b r h+c = p (n+b) := by unfold c; omega
    rw [eq]
  · change (4*h+1)*unitSize b r ≤ c
    unfold c
    omega
  · change c+(p (n+b+t)-p (n+b)) ≤ (4*h+3)*unitSize b r
    unfold c
    omega

theorem pivot_span {n b r h H t : ℕ} (piv : Pivot n b r h H t) :
    p (n+b+t) - p (n+b) ≤ 2^(b-(r+2)) := by
  have h1 := piv.near
  have h2 := piv.last
  rw [Nat.sub_le_iff_le_add, Nat.add_comm (2^(b-(r+2)))]
  exact h2.trans h1

theorem pivot_exit {n b r H t d : ℕ} (piv : Pivot n b r 0 H t)
    (hd : 0 < d) (budget : 2*d ≤ 2^r) (integral : ∃ z : ℤ, (d:ℝ)*G n = z) :
    (2:ℝ)^(b+t) < 2*d*G (n+(b+t)) ∧
    ∃ i < OneGap251.horizon (n+(b+t)), LargeGap (n+(b+t)) (b+t) d i := by
  have w := pivot_words piv t le_rfl
  exact ⟨exit_lower n _ r d hd budget w integral, forced_gap n _ r d hd budget w integral⟩

def QuietPivot : Prop := ∀ d : ℕ, 0 < d → ∃ n b r H t : ℕ,
    2*d ≤ 2^r ∧ Pivot n b r 0 H t ∧
    ∀ i < OneGap251.horizon (n+(b+t)), ¬ LargeGap (n+(b+t)) (b+t) d i

theorem pivot_pinned (hw : QuietPivot) : type_of% @Erdos251.erdos_251 := by
  apply pinned
  intro d hd
  obtain ⟨n,b,r,H,t,budget,piv,quiet⟩ := hw d hd
  exact ⟨n,b+t,r,budget,pivot_words piv t le_rfl,quiet⟩

end Window251
#print axioms Window251.pivot_words
#print axioms Window251.pivot_span
#print axioms Window251.pivot_exit
#print axioms Window251.pivot_pinned
