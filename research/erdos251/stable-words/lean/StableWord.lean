import WindowCode

/-!
The indicated leading digits remain unchanged when genuine later primes
are included one at a time. Only their total distance from the entry
prime is bounded. No residue condition is required after entry.
-/
noncomputable section
namespace Window251
open Remote251

def Guard (n k r h : ℕ) : Prop :=
  (4*h+1)*2^k ≤ 2^(r+2)*(word n k % 2^k) ∧
  2^(r+2)*(word n k % 2^k) ≤ (4*h+3)*2^k

theorem word_append (n b t : ℕ) :
    word n (b+t) = 2^t * word n b + word (n+b) t := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    rw [← Nat.add_assoc b t,word,show word (n+b) (t+1) = 2*word (n+b) t + g (n+b+t) by rfl,ih,pow_succ,← Nat.add_assoc n b]
    ring

theorem cost_span (n t : ℕ) : word n t ≤ 2^t * (p (n+t)-p n) := by
  induction t with
  | zero => simp [word]
  | succ t ih =>
    have inc : p (n+t) ≤ p (n+t+1) := p_strictMono.monotone (by omega)
    have lo : p n ≤ p (n+t) := p_strictMono.monotone (by omega)
    have eq : p (n+(t+1))-p n = p (n+t)-p n + g (n+t) := by
      unfold g
      rw [← Nat.add_assoc n t 1]
      omega
    rw [word,eq,pow_succ',Nat.mul_add]
    have gt : g (n+t) ≤ 2*2^t * g (n+t) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have le := Nat.mul_le_mul_left 2 ih
    rw [← Nat.mul_assoc] at le
    exact Nat.add_le_add le gt

theorem stable_remainder (n b r h a c t : ℕ)
    (hb : r+2 ≤ b) (hh : h < 2^r)
    (earlier : ∀ i < b, p (n+i) ≡ a [MOD 2^b])
    (here : p (n+b) ≡ a+c [MOD 2^b])
    (lo : (4*h+1)*2^(b-(r+2)) ≤ c)
    (hi : c+(p (n+b+t)-p (n+b)) ≤ (4*h+3)*2^(b-(r+2))) :
    Guard n (b+t) r h := by
  let M := 2^(b-(r+2))
  have split : 2^(r+2) * M = 2^b := by
    unfold M
    rw [← pow_add,Nat.add_sub_of_le hb]
  have lt : 4*h+3 < 2^(r+2) := by rw [pow_add]; omega
  have gt : (4*h+3)*M < 2^b := by
    exact (Nat.mul_lt_mul_of_pos_right lt (show 0 < M by unfold M; positivity)).trans_eq split
  have bound : 2^t*c + word (n+b) t ≤ 2^t*((4*h+3)*M) := by
    exact (Nat.add_le_add_left (cost_span (n+b) t) _).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hi)
  have size : 2^t*c + word (n+b) t < 2^(b+t) := by
    rw [Nat.add_comm b t,pow_add]
    exact bound.trans_lt (Nat.mul_lt_mul_of_pos_left gt (by positivity))
  have congr := (entry n b a c (by omega) earlier here).mul_left' (2^t)
  rw [← pow_add,Nat.add_comm t b] at congr
  have eq : word n (b+t) % 2^(b+t) = 2^t*c + word (n+b) t := by
    rw [word_append]
    exact Eq.trans (congr.add_right _) (Nat.mod_eq_of_lt size)
  unfold Guard
  rw [eq]
  have lower : 2^t*((4*h+1)*M) ≤ 2^t*c+word (n+b) t :=
    (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_right _ _)
  have scale (u : ℕ) : 2^(r+2)*(2^t*(u*M)) = u*2^(b+t) := by
    rw [pow_add 2 b t,← split]
    ring
  exact ⟨(scale _).symm.le.trans (Nat.mul_le_mul_left _ lower),
    (Nat.mul_le_mul_left _ bound).trans_eq (scale _)⟩

theorem all_extensions (n b r h a c T : ℕ)
    (hb : r+2 ≤ b) (hh : h < 2^r)
    (earlier : ∀ i < b, p (n+i) ≡ a [MOD 2^b])
    (here : p (n+b) ≡ a+c [MOD 2^b])
    (lo : (4*h+1)*2^(b-(r+2)) ≤ c)
    (hi : c + (p (n+b+T)-p (n+b)) ≤ (4*h+3)*2^(b-(r+2))) :
    ∀ t ≤ T, Guard n (b+t) r h := by
  intro t ht
  apply stable_remainder n b r h a c t hb hh earlier here lo
  have le : p (n+b+t) ≤ p (n+b+T) := p_strictMono.monotone (by omega)
  omega

end Window251
#print axioms Window251.word_append
#print axioms Window251.cost_span
#print axioms Window251.stable_remainder
#print axioms Window251.all_extensions
