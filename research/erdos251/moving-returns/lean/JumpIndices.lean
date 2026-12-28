import JumpBounds

/-!
The increasing list of strict changes of slope. The order and
absence of intermediate changes will be used without a density input.
-/
noncomputable section
namespace Parity251
open Finset
open Classical

namespace Trace

def indices (T : Trace) : ℕ → ℕ
  | 0 => Nat.find (T.more 0)
  | j+1 => Nat.find (T.more (T.indices j+1))

variable (T : Trace)

theorem at_index (j : ℕ) : T.jump (T.indices j) := by
  cases j with
  | zero => exact (Nat.find_spec (T.more 0)).2
  | succ j => exact (Nat.find_spec (T.more (T.indices j+1))).2

theorem index_step (j : ℕ) : T.indices j < T.indices (j+1) :=
  (Nat.find_spec (T.more (T.indices j+1))).1

theorem increasing : StrictMono T.indices := strictMono_nat_of_lt_succ T.index_step

theorem between (j k : ℕ) (a : T.indices j < k) (b : k < T.indices (j+1)) :
    ¬ T.jump k := fun h => b.not_ge (Nat.find_min' (T.more (T.indices j+1)) ⟨a,h⟩)

end Trace

end Parity251
#print axioms Parity251.Trace.at_index
#print axioms Parity251.Trace.index_step
#print axioms Parity251.Trace.increasing
#print axioms Parity251.Trace.between
