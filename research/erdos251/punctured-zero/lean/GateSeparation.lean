import OrderedInsert

/-!
A strict separation at the center and the room on both sides of the
center prevent two ordered local records from passing together.
-/
namespace Info251

variable {x y : ℕ → ℤ} {i j d H r : ℕ}

theorem upper_separation (initial : ∀ k < i, x k = y k)
    (l : ∀ k < i+j, |x k| ≤ H) (h : ∀ k < i+j, |y k| ≤ H) :
    horner y (i+j) - horner x (i+j) ≤ 2*(2^j-1)*(H:ℤ) := by
  have u := abs_le.mp (horner_box (x:=fun k => x (i+k))
    (j:=j) (K:=H) (fun k hk => l _ (by omega)))
  have v := abs_le.mp (horner_box (x:=fun k => y (i+k))
    (j:=j) (K:=H) (fun k hk => h _ (by omega)))
  rw [horner_join,horner_join x,agree_prefix initial]
  linarith only [u.1,v.2]

theorem disjoint_gate (hd : 0 < d)
    (lg : 2*d*H < 2^i) (rg : 2*H < 2^r)
    (initial : ∀ k < i, x k = y k) (first : x i < y i) (ordered : ∀ k, x k ≤ y k)
    (l : ∀ k < i+1+r, |x k| ≤ H) (h : ∀ k < i+1+r, |y k| ≤ H)
    (one : Gate x (i+1+r) d H) (two : Gate y (i+1+r) d H) : False := by
  obtain ⟨z,a⟩ := one
  obtain ⟨w,b⟩ := two
  have st := lower_separation initial first ordered r
  have lo : 2*(H:ℤ) < 2^r := by exact_mod_cast rg
  have dl := mul_lt_mul_of_pos_left (lo.trans_le st)
    (show (0:ℤ) < d by exact_mod_cast hd)
  have zw : z < w := by
    by_contra! c
    have t := mul_le_mul_of_nonneg_left c (by positivity : (0:ℤ) ≤ 2^(i+1+r))
    linarith only [t,dl,(abs_le.mp a).1,(abs_le.mp b).2]
  have step := mul_le_mul_of_nonneg_left (show z+1 ≤ w by omega)
    (by positivity : (0:ℤ) ≤ 2^(i+1+r))
  have nl : i+1+r = i+(r+1) := by omega
  have up := upper_separation (j:=r+1) initial
    (fun k hk => l _ (by omega)) (fun k hk => h _ (by omega))
  rw [← nl] at up
  have dh := mul_le_mul_of_nonneg_left up (Int.natCast_nonneg d)
  have hi : 2*(d:ℤ)*H < 2^i := by exact_mod_cast lg
  have top : 2*(d:ℤ)*H*2^(r+1) < 2^(i+1+r) := by
    rw [nl,pow_add (2:ℤ) i (r+1)]
    exact mul_lt_mul_of_pos_right hi (by positivity)
  linarith only [step,dh,top,(abs_le.mp a).2,(abs_le.mp b).1]

end Info251
#print axioms Info251.upper_separation
#print axioms Info251.disjoint_gate
