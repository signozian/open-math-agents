import ObservedWords

/-!
Lucas certificates for the finite prime windows. The modular
powers are small integer operations reduced in the Lean kernel.
There is no native evaluation in this certificate checker.
-/
namespace Collision251
namespace Lucas

def binary (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, k => ((binary p a t (k/2))^2 * a^(k%2))%p

theorem binary_cast (p a t k : ℕ) (h : k < 2^t) :
    (binary p a t k : ZMod p) = (a:ZMod p)^k := by
  induction t generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    simp [binary,this]
  | succ t ih =>
    have m : k/2 < 2^t := by rw [pow_succ] at h; omega
    rw [binary,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ m,Nat.cast_pow,
      ← pow_mul,← pow_add,show k/2*2+k%2=k by omega]

theorem lucas_eq {p a k : ℕ} (l : 1 < p) (h : k < 2^64) :
    (a:ZMod p)^k=1 ↔ binary p a 64 k=1 := by
  have lt : binary p a 64 k < p := by
    rw [show 64=63+1 by rfl,binary]
    exact Nat.mod_lt _ (by omega)
  rw [← binary_cast p a _ _ h,← Nat.cast_one (R:=ZMod p),
      ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt l]

def Factors (qs : List ℕ) := ∀ q ∈ qs, Nat.Prime q

theorem nil : Factors [] := by simp [Factors]

theorem step {p : ℕ} {qs : List ℕ} (h : p.Prime) (t : Factors qs) :
    Factors (p::qs) := by
  intro q v
  rcases List.mem_cons.mp v with rfl|g
  · exact h
  · exact t q g

theorem covered {q : ℕ} {qs : List ℕ} (t : Factors qs) (u : q.Prime)
    (b : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => exact False.elim (u.not_dvd_one b)
  | cons r rs ih =>
    rw [List.prod_cons,u.dvd_mul] at b
    rcases b with y|y
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq u (t r (by simp))).mp y))
    · exact List.mem_cons.mpr (Or.inr (ih (fun a m => t a (List.mem_cons_of_mem _ m)) y))

def verify (p a : ℕ) (qs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2^64) && decide (qs.prod = p-1) &&
    decide (binary p a 64 (p-1)=1) &&
    qs.all (fun q => decide (binary p a 64 ((p-1)/q) ≠ 1))

theorem certified (p a : ℕ) {qs : List ℕ} (t : Factors qs)
    (h : verify p a qs = true) : Nat.Prime p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨lo,hi⟩,pr⟩,base⟩,checks⟩ := h
  apply lucas_primality p (a:ZMod p)
  · exact (lucas_eq lo (by omega)).mpr base
  intro q u dv
  have atQ : q ∈ qs := covered t u (by rwa [pr])
  intro e
  have k : (p-1)/q < 2^64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact checks q atQ ((lucas_eq lo k).mp e)

end Lucas
end Collision251
#print axioms Collision251.Lucas.binary_cast
#print axioms Collision251.Lucas.certified
