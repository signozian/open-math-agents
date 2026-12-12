import Alignment

/-!
The maximum of finitely many individually discounted prime gaps
dominates the complete infinite prime-gap tail. The terminal estimate
uses the elementary quadratic prime bound in the window-sieve study.
-/

noncomputable section
namespace OneGap251
open Finset Remote251

def horizon (e : ℕ) := 32 + 4*(e+8).log2
def charge (e h : ℕ) : ℝ := ((h:ℝ)+1)*(h+2)*g (e+h) / 2^(h+1)

theorem inside (e : ℕ) : 0 ∈ range (horizon e) := by
  rw [mem_range,horizon]
  omega

def cap (e : ℕ) := (range (horizon e)).sup' ⟨0,inside e⟩ (charge e)

theorem charge_le (e h : ℕ) (hh : h < horizon e) : charge e h ≤ cap e :=
  le_sup' (charge e) (mem_range.mpr hh)

theorem cap_attained (e : ℕ) : ∃ h < horizon e, cap e = charge e h := by
  obtain ⟨h,hh,eq⟩ := exists_mem_eq_sup' (s := range (horizon e)) ⟨0,inside e⟩ (charge e)
  exact ⟨h,mem_range.mp hh,eq⟩

theorem cap_ge_one (e : ℕ) : 1 ≤ cap e := by
  have one : (1:ℝ) ≤ g e := by exact_mod_cast g_pos e
  have a := charge_le e 0 (mem_range.mp (inside e))
  norm_num [charge] at a
  linarith

theorem terminal_room (e : ℕ) :
    ((horizon e:ℝ)+1) * G (e+horizon e) ≤ 2^horizon e := by
  let v := e+8
  let J := horizon e
  have vl : 1 ≤ v := by unfold v; omega
  have top : J ≤ 8*v := by
    have := Nat.log2_le_self v
    change 32+4*v.log2 ≤ 8*v
    unfold v at *
    omega
  have scale : 100*(J+1)*(e+J+8)^2 ≤ 2^J := by
    have h := Nat.lt_log2_self (n:=v)
    have h1 : J+1 ≤ 9*v := by omega
    have h2 : e+J+8 ≤ 9*v := by unfold v at *; omega
    calc
      _ ≤ 100*(9*v)*(9*v)^2 := by gcongr
      _ = 72900*v^3 := by ring
      _ ≤ 2^28*v^4 := by
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right vl (by decide))
      _ ≤ 2^28*(2^(v.log2+1))^4 := by gcongr
      _ = 2^J := by
        rw [← pow_mul,← pow_add]
        congr 1
        change 28+(v.log2+1)*4 = 32+4*v.log2
        omega
  have a := G_le_poly (e+J)
  push_cast at a
  have b : G (e+J) ≤ 100*((e:ℝ)+J+8)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) J]
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (J:ℝ)+1)).trans ?_
  rw [← mul_assoc,mul_comm ((J:ℝ)+1)]
  exact_mod_cast scale

theorem cost_bound (e t : ℕ) (ht : t ≤ horizon e) :
    G e - G (e+t)/2^t ≤ cap e - cap e/((t:ℝ)+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have lt : t < horizon e := ht
    have prev := ih lt.le
    have h := charge_le e t lt
    have piece : (g (e+t):ℝ)/2^(t+1) ≤ cap e/((t:ℝ)+1) - cap e/((t:ℝ)+2) := by
      unfold charge at h
      rw [div_le_iff₀ (by positivity)] at h
      field_simp
      linarith only [h]
    have eq : G (e+t)/2^t - G (e+t+1)/2^(t+1) = (g (e+t):ℝ)/2^(t+1) := by
      rw [G_succ,pow_succ]
      field_simp
      ring
    rw [← Nat.add_assoc e t 1,Nat.cast_succ,show (t:ℝ)+1+1=t+2 by ring]
    linarith only [eq,piece,prev]

theorem tail_le (e : ℕ) : G e ≤ cap e := by
  have last : G (e+horizon e)/2^horizon e ≤ cap e/((horizon e:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
    exact (terminal_room e).trans (le_mul_of_one_le_left (by positivity) (cap_ge_one e))
  linarith only [last,cost_bound e (horizon e) le_rfl]

#print axioms OneGap251.terminal_room
#print axioms OneGap251.cap_attained
#print axioms OneGap251.tail_le
end OneGap251
