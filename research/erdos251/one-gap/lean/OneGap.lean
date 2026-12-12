import Past

/-!
A one-gap equivalence for the exact Erdős 251 statement. The multiplier,
width and requested size of a future gap are set before seeing that gap.
Every comparison in the final proposition is between natural numbers.
-/

noncomputable section
namespace OneGap251
open Finset Remote251 Response251 Alignment251

def observed (e d : ℕ) := residue (e-depth e) (depth e) d
def prediction (e d : ℕ) := back (e-depth e) (depth e) d 1

/-- A single offset h attests to the prediction. -/
def Witness (e d A h : ℕ) : Prop :=
  2^(h+1) * observed e d ≤ A*d*(h+1)*(h+2)*g (e+h)

def Met (e d A : ℕ) : Prop := ∃ h < horizon e, Witness e d A h

theorem as_real (e d A h : ℕ) (hd : 0 < d) :
    Witness e d A h ↔ prediction e d ≤ (A:ℝ)*charge e h := by
  unfold Witness prediction back charge observed
  rw [Nat.cast_one,mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have l : ((residue (e-depth e) (depth e) d:ℕ):ℝ)*2^(h+1) =
      ((2^(h+1) * residue (e-depth e) (depth e) d:ℕ):ℝ) := by
    push_cast
    ring
  have r : (A:ℝ)*(((h:ℝ)+1)*(h+2)*g (e+h))*d =
      ((A*d*(h+1)*(h+2)*g (e+h):ℕ):ℝ) := by push_cast; ring
  rw [l,r,Nat.cast_le]

theorem met_iff (e d A : ℕ) (hd : 0 < d) :
    Met e d A ↔ prediction e d ≤ (A:ℝ)*cap e := by
  constructor
  · rintro ⟨h,hh,ok⟩
    exact ((as_real e d A h hd).mp ok).trans
      (mul_le_mul_of_nonneg_left (charge_le e h hh) (by positivity))
  · intro test
    obtain ⟨h,hh,eq⟩ := cap_attained e
    rw [eq] at test
    exact ⟨h,hh,(as_real e d A h hd).mpr test⟩

theorem prediction_nonneg (e d : ℕ) : 0 ≤ prediction e d := by
  unfold prediction back
  positivity

theorem phase_at (n k d : ℕ) (hd : 0 < d) (hdv : d ∣ factor n)
    (reaches : k ≤ depth (n+k)) :
    ∃ z : ℤ, (2:ℝ)^k * (2^n*((factor n:ℝ)*G 0)-z) =
        (factor n:ℝ)*(G (n+k)-prediction (n+k) d) := by
  let e := n+k
  let K := depth e
  have good : K ≤ n+k := min_le_left _ _
  have sub : k ≤ K := reaches
  obtain ⟨z,hz⟩ := phase_identity (e-K) K 1 d (by decide) hd
  rw [Nat.sub_add_cancel (show K ≤ e from good),Nat.cast_one,div_one,mul_one] at hz
  change G (n+k)-prediction (n+k) d =
    (2:ℝ)^K/d * (2^(e-K)*((d:ℝ)*G 0)-z) at hz
  obtain ⟨v,hv⟩ := hdv
  refine ⟨(2:ℤ)^(K-k)*v*z,?_⟩
  have j : n = (K-k)+(e-K) := by unfold e; omega
  have a : (2:ℝ)^n = 2^(K-k)*2^(e-K) := by rw [← pow_add,← j]
  have b : (2:ℝ)^K = 2^k*2^(K-k) := by rw [← pow_add,Nat.add_sub_of_le sub]
  rw [hz,hv,a,b]
  push_cast
  field_simp

theorem close_if_met (n k d A : ℕ) (hd : 0 < d) (hdv : d ∣ factor n)
    (hA : A ≤ factor n) (reaches : k ≤ depth (n+k))
    (control : (allowance n:ℝ)*cap (n+k) ≤ 2^k)
    (met : Met (n+k) d A) :
    Close (G 0) factor n := by
  have cp := cap_ge_one (n+k)
  have f1 : (1:ℝ) ≤ factor n := by exact_mod_cast factor_pos n
  have up : prediction (n+k) d ≤ (factor n:ℝ)*cap (n+k) :=
    ((met_iff _ d A hd).mp met).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hA) (by linarith))
  have gd : G (n+k) ≤ (factor n:ℝ)*cap (n+k) :=
    (tail_le _).trans (le_mul_of_one_le_left (by linarith) f1)
  have small : |G (n+k) - prediction (n+k) d| ≤ (factor n:ℝ)*cap (n+k) := by
    rw [abs_le]
    constructor <;> linarith only [up,gd,G_pos (n+k),prediction_nonneg (n+k) d]
  obtain ⟨z,hz⟩ := phase_at n k d hd hdv reaches
  refine ⟨z,?_⟩
  have h := congrArg (fun x : ℝ => |x|) hz
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k),
     abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (factor n))] at h
  have paid := mul_le_mul_of_nonneg_left small
    (show (0:ℝ) ≤ 8*factor n*factor (n+1) by positivity)
  have eq := congrArg (fun x : ℝ => 8*factor (n+1)*x) h
  unfold allowance at control
  push_cast at control
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2^k by positivity)).mp
  linarith only [paid,eq,control]

theorem rational_met (rat : ¬ (type_of% @Erdos251.erdos_251)) :
    ∃ E, ∀ e ≥ E, Met e (multiplier e) 1 := by
  change ¬Irrational total at rat
  obtain ⟨x,hx⟩ := exists_rat_of_not_irrational rat
  let y := x/2
  have yr : classicalTotal=(y:ℝ) := by
    rw [classicalTotal_eq,hx]
    simp [y]
  obtain ⟨N,hN⟩ := absorbs _ y.den_pos
  refine ⟨2*N,?_⟩
  intro e he
  have pos : 0 < multiplier e := factor_pos _
  obtain ⟨v,hv⟩ := hN (e/2) (by omega)
  let m := e-depth e
  have repr : classicalTotal = (y.num:ℝ) / (2^0 * (y.den:ℝ)) := by
    rw [yr,Rat.cast_def]; simp
  obtain ⟨z,hz⟩ := integer_at_rank (m:=m) y.num y.den_pos (Nat.zero_le m) repr
  have a : ∃ t : ℤ, (multiplier e:ℝ)*G m=t := by
    refine ⟨(v:ℤ)*z,?_⟩
    rw [multiplier,hv,hz]
    push_cast
    field_simp [show (y.den:ℝ)≠0 by exact_mod_cast y.den_nz]
  have first := back_upper m (depth e) (multiplier e) 1 pos a
  rw [show m+depth e=e by exact Nat.sub_add_cancel (min_le_left _ _),
    Nat.cast_one,div_one] at first
  rw [met_iff _ _ _ pos,Nat.cast_one,one_mul]
  exact first.trans (tail_le e)

theorem simultaneous_misses (irr : type_of% @Erdos251.erdos_251) :
    ∀ E, ∃ e ≥ E, ∀ d : ℕ, d ∣ multiplier e → ¬Met e d (multiplier e) := by
  intro E
  by_contra! no
  have quiet (n : ℕ) (hn : max E 128 ≤ n) : Close (G 0) factor n := by
    obtain ⟨k,_,hk,reaches,control⟩ := coverage n (by omega)
    obtain ⟨d,dvd,met⟩ := no (n+k) (by omega)
    have h : (n+k)/2 ≤ n := by omega
    have pos : 0 < multiplier (n+k) := factor_pos _
    exact close_if_met n k d (multiplier (n+k)) (Nat.pos_of_dvd_of_pos dvd pos)
      (dvd.trans (factor_dvd h)) (factor_mono h) reaches control met
  obtain ⟨r,hr⟩ := glued (G 0) factor factor_pos factor_mono (max E 128) quiet
  change Irrational total at irr
  apply irr.ne_rat (2*(r+(p 0:ℚ)))
  rw [G,T,pow_zero,one_mul,pre] at hr
  push_cast at hr ⊢
  linarith

theorem pinned_iff : (type_of% @Erdos251.erdos_251) ↔
    ∀ E, ∃ e ≥ E, ∀ h < horizon e,
      multiplier e ^ 2 * (h+1)*(h+2)*g (e+h) <
      2^(h+1)*observed e (multiplier e) := by
  constructor
  · intro irr E
    obtain ⟨e,he,bad⟩ := simultaneous_misses irr E
    refine ⟨e,he,?_⟩
    intro h hh
    by_contra! cmp
    rw [sq] at cmp
    exact bad (multiplier e) (dvd_refl _) ⟨h,hh,cmp⟩
  · intro w
    by_contra fail
    obtain ⟨E,ok⟩ := rational_met fail
    obtain ⟨e,he,miss⟩ := w E
    obtain ⟨h,hh,met⟩ := ok e he
    have lower : 1 ≤ multiplier e := factor_pos _
    have cost : 1*multiplier e ≤ multiplier e^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ lower
    apply (not_lt_of_ge met)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ cost))) (miss h hh)

#print axioms OneGap251.phase_at
#print axioms OneGap251.rational_met
#print axioms OneGap251.simultaneous_misses
#print axioms OneGap251.pinned_iff
end OneGap251
