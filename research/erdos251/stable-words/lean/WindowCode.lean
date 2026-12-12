import GrowingBit

/-!
Putting a prescribed bit string into a finite fold of actual prime gaps.
The entry condition uses the previous prime positions, so they can be
split arbitrarily among the earlier groups.
-/
noncomputable section
namespace Window251
open Remote251 Growing251

def Exact (e b r h : ℕ) : Prop :=
  b ≤ e ∧ word (e-b) b % 2^b = h*2^(b-r)

theorem gap_class (n Q a w : ℕ) (u : p n ≡ a [MOD Q])
    (v : p (n+1) ≡ a+w [MOD Q]) : g n ≡ w [MOD Q] := by
  apply u.add_left_cancel
  rw [g, Nat.add_sub_of_le (p_strictMono.monotone (Nat.le_succ n))]
  exact v

theorem internal (n Q a : ℕ) (u : p n ≡ a [MOD Q])
    (v : p (n+1) ≡ a [MOD Q]) : Q ∣ g n := by
  exact Nat.modEq_zero_iff_dvd.mp (gap_class n Q a 0 u v)

theorem entry (n b a w : ℕ) (hb : 0 < b)
    (earlier : ∀ i < b, p (n+i) ≡ a [MOD 2^b])
    (here : p (n+b) ≡ a+w [MOD 2^b]) :
    word n b ≡ w [MOD 2^b] := by
  have inside (k : ℕ) (hk : k < b) : 2^b ∣ word n k := by
    induction k with
    | zero => simp [word]
    | succ k ih =>
      have hg := internal (n+k) (2^b) a (earlier k (by omega)) (earlier (k+1) hk)
      rw [word]
      exact dvd_add (dvd_mul_of_dvd_right (ih (by omega)) 2) hg
  cases b with
  | zero => omega
  | succ k =>
    rw [word]
    have v := gap_class (n+k) (2^(k+1)) a w (earlier k (Nat.lt_succ_self k)) here
    simpa using ((dvd_mul_of_dvd_right (inside k (Nat.lt_succ_self k)) 2).modEq_zero_nat.add v)

theorem exact_at (e b r h : ℕ) (he : b ≤ e) (hr : r ≤ b) (hh : h < 2^r)
    (mark : state e ≡ h*2^(b-r) [MOD 2^b]) : Exact e b r h := by
  have ht : h*2^(b-r) < 2^b := by
    calc
      _ < 2^r * 2^(b-r) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ = 2^b := by rw [← pow_add,Nat.add_sub_of_le hr]
  have hw := (suffix e b he).symm.trans mark
  exact ⟨he, Eq.trans hw (Nat.mod_eq_of_lt ht)⟩

theorem place (e D t r h a : ℕ) (he : D ≤ e) (hd : 0 < D)
    (hr : r ≤ D) (hh : h < 2^r)
    (earlier : ∀ i < D, p (e-D+i) ≡ a [MOD 2^D])
    (here : p e ≡ a+h*2^(D-r) [MOD 2^D])
    (after : ∀ i < t+r, 2^(t+D) ∣ g (e+i)) :
    Exact (e+t) (t+D) r h ∧
    (∀ i < r, 2^(t+D) ∣ g (e+t+i)) ∧
    2^(t+D) ∣ word (e+t+r-(t+D)) (t+D) := by
  have ha := entry (e-D) D a (h*2^(D-r)) hd earlier
    (by simpa [Nat.sub_add_cancel he] using here)
  have st := (suffix e D he).trans ha
  have step := propagate e t (2^(t+D)) (fun i hi => after i (by omega))
  have lift := st.mul_left' (2^t)
  rw [← pow_add] at lift
  have shift : 2^t * (h * 2^(D-r)) = h * 2^(t+D-r) := by
    rw [mul_left_comm,← pow_add,Nat.add_sub_assoc hr]
  rw [shift] at lift
  have ht : t+D ≤ e+t := by omega
  have code := exact_at (e+t) (t+D) r h ht (by omega) hh (step.trans lift)
  have more (i : ℕ) (hi : i < r) : 2^(t+D) ∣ g (e+t+i) := by
    rw [Nat.add_assoc]
    exact after (t+i) (by omega)
  refine ⟨code,more,?_⟩
  have endmark := propagate (e+t) r (2^(t+D)) more
  have extra := (step.trans lift).mul_left (2^r)
  have closed : 2^(t+D) ∣ 2^r * (h * 2^(t+D-r)) := by
    rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (show r ≤ t+D by omega)]
    exact dvd_mul_left _ _
  have mod := (suffix (e+t+r) (t+D) (by omega)).symm.trans (endmark.trans extra)
  exact (mod.dvd_iff (dvd_refl _)).mpr closed

end Window251
#print axioms Window251.entry
#print axioms Window251.place
