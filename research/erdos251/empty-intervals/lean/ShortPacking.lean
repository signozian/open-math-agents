import TerminalPacket

/-!
A family of separated real numbers in a narrow interval has a
linear bound on its cardinality. Rational markers with denominators
in one dyadic range will supply the required separation.
-/
noncomputable section
namespace Interval251
open Finset Remote251 Erase251 Zero251 Limit251 Average251
open Classical

variable {n L U e k : ℕ} {A E : Finset ℕ}

theorem real_packet {F : Finset ℝ} {H R x : ℝ} (hp : 0 < H) (rp : 0 < R)
    (sep : apart F R) (near : ∀ y ∈ F, H*|y-x| ≤ 1/2) :
    (F.card:ℝ)*H ≤ H+R := by
  have step (G : Finset ℝ) (sub : G ⊆ F) (ne : G.Nonempty) :
      ∃ y ∈ G, (G.card:ℝ)*H ≤ H+R*(H*(y-x)+1/2) := by
    induction G using induction_on_max with
    | empty => simp at ne
    | insert y G top ih =>
      have no : y ∉ G := fun u => (top _ u).false
      have hy := sub (mem_insert_self _ _)
      refine ⟨y,mem_insert_self _ _,?_⟩
      rw [card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]
      rcases G.eq_empty_or_nonempty with z|u
      · rw [z,card_empty,Nat.cast_zero,zero_add,one_mul]
        have h := (mul_le_mul_of_nonneg_left (neg_le_abs (y-x)) hp.le).trans (near y hy)
        exact le_add_of_nonneg_right (mul_nonneg rp.le (by linarith only [h]))
      · have g := (subset_insert y G).trans sub
        obtain ⟨v,hv,w⟩ := ih g u
        have z := mul_le_mul_of_nonneg_left (sep v (g hv) y hy (top _ hv)) hp.le
        linarith only [w,z]
  rcases F.eq_empty_or_nonempty with z|u
  · rw [z,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨v,hv,t⟩ := step F (Subset.refl _) u
  have w := (mul_le_mul_of_nonneg_left (le_abs_self (v-x)) hp.le).trans (near v hv)
  linarith only [t,mul_le_mul_of_nonneg_left w rp.le]

def nodeSet (n L U e k : ℕ) :=
  (packet n L U e k).image (fun A => node n A n)

def denomSet (n L U e k : ℕ) :=
  (packet n L U e k).image (first n)

theorem node_apart (n L U e k : ℕ) : apart (nodeSet n L U e k) (2^(2*k)) := by
  intro x hx y hy lt
  obtain ⟨A,a,rfl⟩ := mem_image.mp hx
  obtain ⟨E,b,rfl⟩ := mem_image.mp hy
  apply (combined_clear (node_first n A n) (node_first n E n)).far
    (Nat.mul_pos (first_pos _ _) (first_pos _ _)) _ lt
  have v := bin_ceiling n k A (packet_shape a).1
  have w := bin_ceiling n k E (packet_shape b).1
  rw [two_mul,pow_add]
  exact_mod_cast Nat.mul_le_mul v w

theorem denom_nodes (n L U e k : ℕ) :
    (denomSet n L U e k).card ≤ (nodeSet n L U e k).card := by
  let F := packet n L U e k
  have pick (b : ℕ) (hb : b ∈ denomSet n L U e k) :
      ∃ A ∈ F, first n A = b := mem_image.mp hb
  choose! f hf using pick
  apply card_le_card_of_injOn (fun b => node n (f b) n)
  · exact fun b hb => mem_image.mpr ⟨f b,(hf b hb).1,rfl⟩
  · intro b hb c hc eq
    exact (hf b hb).2.symm.trans
      ((one_denominator (packet_shape (hf b hb).1).1 (packet_shape (hf c hc).1).1 eq).trans
        (hf c hc).2)

end Interval251
#print axioms Interval251.real_packet
#print axioms Interval251.node_apart
#print axioms Interval251.denom_nodes
