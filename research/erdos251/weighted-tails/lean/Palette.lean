import GrowingBit

/-!
Five prescribed even residues in a fixed order. After a reset, entry to
any strictly later occupied group forces a nonzero state modulo sixteen.
A sufficiently long final run moves this to the chosen top bit.
-/

namespace Scales251
open Remote251 Growing251

def colour (i : ℕ) : ℤ :=
  if i=0 then 0 else if i=1 then 8 else if i=2 then 2 else if i=3 then 4 else 6

def reachable (i : ℕ) (u : ℤ) : Prop :=
  u%16=0 ∨ (1 ≤ i ∧ u%16=8) ∨ (2 ≤ i ∧ (u%16=2 ∨ u%16=10 ∨ u%16=14)) ∨
    (3 ≤ i ∧ (u%16=4 ∨ u%16=12)) ∨ 4 ≤ i

theorem init_colour (i : ℕ) (hi : i < 5) : reachable i (colour i) := by
  unfold reachable colour
  split_ifs <;> omega

theorem next_colour (i j : ℕ) (u v : ℤ) (h : i ≤ j) (hj : j < 5)
    (ok : reachable i u) (step : v ≡ 2*u-colour j [ZMOD 16]) :
    reachable j v := by
  unfold reachable at *
  unfold Int.ModEq colour at step
  split_ifs at step <;> omega

theorem exclude_colour (i j : ℕ) (u : ℤ) (h : i < j) (hj : j < 5)
    (ok : reachable i u) : ¬ u ≡ colour j [ZMOD 16] := by
  unfold reachable at ok
  unfold Int.ModEq colour
  split_ifs <;> omega

noncomputable def counter (a : ℤ) (e : ℕ) := (p e:ℤ)-a-2*(state e:ℤ)

theorem counter_step (a : ℤ) (e : ℕ) :
    counter a (e+1) = 2*counter a e-((p (e+1):ℤ)-a) := by
  rw [counter,counter,advance,g]
  push_cast [Nat.cast_sub (p_strictMono.monotone (Nat.le_succ e))]
  ring

theorem reached (a : ℤ) (s k : ℕ) (idx : ℕ → ℕ)
    (order : Monotone idx) (hj : idx (s+k) < 5)
    (sites : ∀ i ≤ k, (p (s+i):ℤ)-a ≡ colour (idx (s+i)) [ZMOD 16])
    (zero : 16 ∣ state s) :
    reachable (idx (s+k)) (counter a (s+k)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero] at hj ⊢
    have same : counter a s ≡ colour (idx s) [ZMOD 16] := by
      have mark := sites 0 le_rfl
      rw [Nat.add_zero] at mark
      obtain ⟨z,hz⟩ := zero
      unfold counter Int.ModEq
      rw [hz]
      unfold Int.ModEq at mark
      push_cast
      omega
    unfold Int.ModEq at same
    unfold reachable
    rw [same]
    exact init_colour _ hj
  | succ k ih =>
    rw [← Nat.add_assoc] at hj ⊢
    have earlier := order (Nat.le_succ (s+k))
    have valid := ih (earlier.trans_lt hj) (fun i hi => sites i (by omega))
    apply next_colour _ _ _ _ earlier hj valid
    rw [counter_step]
    have mark := sites (k+1) le_rfl
    rw [← Nat.add_assoc] at mark
    exact (Int.ModEq.refl _).sub mark

theorem nonzero_at_entry (a : ℤ) (s k : ℕ) (idx : ℕ → ℕ)
    (order : Monotone idx) (hj : idx (s+k+1) < 5)
    (sites : ∀ i ≤ k+1, (p (s+i):ℤ)-a ≡ colour (idx (s+i)) [ZMOD 16])
    (zero : 16 ∣ state s) (entry : idx (s+k) < idx (s+k+1)) :
    ¬16 ∣ state (s+k+1) := by
  have ok := reached a s k idx order (entry.trans hj) (fun i hi => sites i (by omega)) zero
  intro hit
  apply exclude_colour _ _ _ entry hj ok
  have mark := sites (k+1) le_rfl
  rw [← Nat.add_assoc] at mark
  refine Int.ModEq.trans ?_ mark
  have id : (p (s+k+1):ℤ)-a-counter a (s+k) = state (s+k+1) := by
    rw [counter,advance,g]
    push_cast [Nat.cast_sub (p_strictMono.monotone (Nat.le_succ (s+k)))]
    ring
  rw [Int.modEq_iff_dvd,id]
  exact_mod_cast hit

theorem top_after_entry (a : ℤ) (s k b : ℕ) (idx : ℕ → ℕ)
    (hb : 3 ≤ b) (late : b+1 ≤ s+k+1)
    (order : Monotone idx) (hj : idx (s+k+1) < 5)
    (sites : ∀ i ≤ k+1, (p (s+i):ℤ)-a ≡ colour (idx (s+i)) [ZMOD 16])
    (zero : 16 ∣ state s) (entry : idx (s+k) < idx (s+k+1))
    (run : ∀ i < 2*b+2, 2^(b+1) ∣ g (s+k+1+i)) :
    ∃ e : ℕ, s+k+1 ≤ e ∧ e ≤ s+k+1+b ∧
      word (e-(b+1)) (b+1) ≡ 2^b [MOD 2^(b+1)] ∧
      word (e+1-(b+1)) (b+1) ≡ 0 [MOD 2^(b+1)] ∧
      ∀ i < b+1, 2^(b+1) ∣ g (e+i) := by
  have low : 16 ∣ 2^(b+1) := pow_dvd_pow 2 (show 4 ≤ b+1 by omega)
  exact top_bit _ _ late
    (fun h => nonzero_at_entry a s k idx order hj sites zero entry (dvd_trans low h)) run

#print axioms Scales251.nonzero_at_entry
#print axioms Scales251.top_after_entry
end Scales251
