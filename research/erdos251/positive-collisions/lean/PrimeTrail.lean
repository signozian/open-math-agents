import PrimeTrees

/-!
Verify an entire consecutive run, not just its listed primes.
Every integer between successive labels has a stored proper divisor.
-/
noncomputable section
namespace Collision251
open Remote251

def sieve : ℕ → List ℕ → Bool
  | _, [] => true
  | a, d::ds =>
      decide (1 < d) && decide (d < a) && decide (a%d=0) && sieve (a+1) ds

theorem no_prime {a b : ℕ} {ds : List ℕ} (h : sieve a ds = true)
    (l : a ≤ b) (u : b < a+ds.length) : ¬ b.Prime := by
  induction ds generalizing a with
  | nil => simp only [List.length_nil,Nat.add_zero] at u; omega
  | cons d ds ih =>
    simp only [sieve,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨p,q⟩,w⟩,g⟩ := h
    rw [List.length_cons] at u
    by_cases eq : a=b
    · subst b
      intro pr
      have := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero w)
      omega
    · exact ih g (by omega) (by omega)

theorem next_prime {a b i : ℕ} (start : p i=a) (endp : b.Prime)
    (ds : List ℕ) (len : a+1+ds.length=b)
    (h : sieve (a+1) ds=true) : p (i+1)=b := by
  have g : p i < p (i+1) := p_strictMono (Nat.lt_succ_self _)
  rcases lt_trichotomy (p (i+1)) b with l|t|r
  · exact False.elim (no_prime h (by omega : a+1 ≤ p (i+1)) (by omega)
      (Nat.prime_nth_prime _))
  · exact t
  · have y : b ≤ p i := Nat.le_nth_of_lt_nth_succ r endp
    omega

theorem sample_cons (i n : ℕ) : sample i (n+1) = p i :: sample (i+1) n := by
  simp only [sample,List.range_succ_eq_map,List.map_cons,Nat.add_zero,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  rw [show i+k.succ=i+1+k by omega]

structure Trail (a : ℕ) (xs : List ℕ) : Prop where
  prime : a.Prime
  covers : ∀ i, p i=a → sample i xs.length=xs

theorem singleton_trail {a : ℕ} (h : a.Prime) : Trail a [a] :=
  ⟨h,fun i t => by simp [sample,t]⟩

theorem prepend {a b : ℕ} {xs : List ℕ} (prime : a.Prime)
    (next : Trail b xs) (ds : List ℕ)
    (len : a+1+ds.length=b) (h : sieve (a+1) ds=true) :
    Trail a (a::xs) := by
  refine ⟨prime,fun i s => ?_⟩
  rw [List.length_cons,sample_cons,s,next.covers _ (next_prime s next.prime ds len h)]

theorem Trail.occurs {a : ℕ} {xs : List ℕ} (t : Trail a xs) :
    ∃ i, p i=a ∧ sample i xs.length=xs :=
  ⟨Nat.count Nat.Prime a,Nat.nth_count t.prime,t.covers _ (Nat.nth_count t.prime)⟩

end Collision251
#print axioms Collision251.no_prime
#print axioms Collision251.next_prime
#print axioms Collision251.prepend
#print axioms Collision251.Trail.occurs
