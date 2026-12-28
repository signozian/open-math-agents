import RaisedBound
import WaitingBound

/-!
A path certificate has two roles. It forces every height schedule
without a large value past a specified lower bound. In strict mode
it also realizes a smaller maximum on the half-open time interval.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

def Witness (n h m l : ℕ) : Prop :=
  ∃ F : ℕ → ℕ, Monotone F ∧ (∀ i, h ≤ F i ∧ F i ≤ l) ∧
    ∀ i, n ≤ i → i < m → Low i (F i)

structure Route (strict : Bool) (n h m l : ℕ) : Prop where
  time : n ≤ m
  growth : h ≤ l
  barrier : ∀ F : ℕ → ℕ, Monotone F → h ≤ F n →
    (∀ i, i < 65536 → ¬ High i (F i)) → l ≤ F m
  upper : strict = true → Witness n h m l

variable {strict : Bool} {n h m l j t b d : ℕ}

theorem Witness.join (left : Witness n h m l) (right : Witness m l j t)
    (u : h ≤ l) (v : l ≤ t) : Witness n h j t := by
  obtain ⟨F,a,f,y⟩ := left
  obtain ⟨G,c,g,z⟩ := right
  refine ⟨fun i => if i < m then F i else G i,?_,?_,?_⟩
  · intro i k r
    dsimp
    split_ifs with s w w
    · exact a r
    · exact (f i).2.trans (g k).1
    · omega
    · exact c r
  · intro i
    dsimp
    split
    · exact ⟨(f i).1,(f i).2.trans v⟩
    · exact ⟨u.trans (g i).1,(g i).2⟩
  · intro i r s
    dsimp
    split
    · exact y i r (by assumption)
    · exact z i (by omega) s

theorem Route.join (left : Route strict n h m l) (right : Route strict m l j t) :
    Route strict n h j t :=
  ⟨left.time.trans right.time,left.growth.trans right.growth,
    fun F a b p => right.barrier F a (left.barrier F a b p) p,
    fun f => (left.upper f).join (right.upper f) left.growth right.growth⟩

theorem Route.rise (g : lowerOK n h b d) :
    Route strict n h n (b+d) := by
  have m := fun {L : ℕ} => lower_barrier (l:=L) g
  obtain ⟨u,_,_,_,f,_⟩ := g
  refine ⟨le_rfl,f.le,?_,?_⟩
  · intro F _ c e
    by_contra! v
    exact e n u (m c v)
  · intro _
    exact ⟨fun _ => h,monotone_const,fun _ => ⟨le_rfl,f.le⟩,fun _ p q => (q.not_ge p).elim⟩

theorem Route.wait (a : strict = true → Low n h) :
    Route strict n h (n+1) h :=
  ⟨Nat.le_succ _,le_rfl,fun _ m r _ => r.trans (m (Nat.le_succ _)),
    fun h' => ⟨fun _ => h,monotone_const,fun _ => ⟨le_rfl,le_rfl⟩,by
      intro i x y
      have : i=n := by omega
      subst i
      exact a h'⟩⟩

theorem Route.nil (n h : ℕ) : Route strict n h n h :=
  ⟨le_rfl,le_rfl,fun _ _ u _ => u,fun _ =>
    ⟨fun _ => h,monotone_const,fun _ => ⟨le_rfl,le_rfl⟩,fun _ p q => (q.not_ge p).elim⟩⟩

end Parity251
#print axioms Parity251.Witness.join
#print axioms Parity251.Route.join
#print axioms Parity251.Route.rise
#print axioms Parity251.Route.wait
#print axioms Parity251.Route.nil
