import PartitionLoss

/-!
Two different choices within a finite block may deliver exactly the
same value at a prescribed terminal state. The arithmetic test uses
one linear equation. The preceding list can be arbitrary.
-/
noncomputable section
namespace Limit251

def eval : List ℝ → ℝ → ℝ
  | [], t => t
  | a::s, t => (a+eval s t)/2

def horner (s : List ℕ) := s.foldl (fun a p => 2*a+p) 0

theorem eval_append (s r : List ℝ) (t : ℝ) :
    eval (s++r) t = eval s (eval r t) := by
  induction s with
  | nil => simp [eval]
  | cons a s ih => simp only [List.cons_append,eval,ih]

theorem eval_gap (s : List ℝ) (x y : ℝ) :
    eval s x - eval s y = (x-y)/2^s.length := by
  induction s with
  | nil => simp [eval]
  | cons a s ih =>
    rw [eval,eval,List.length_cons,pow_succ,← div_div]
    linarith only [ih]

theorem horner_eval (s : List ℕ) (t : ℝ) :
    eval (s.map Nat.cast) t = ((horner s:ℝ)+t)/2^s.length := by
  have aux (r : List ℕ) (a : ℕ) :
      ((r.foldl (fun v p => 2*v+p) a:ℕ):ℝ)+t =
        2^r.length*((a:ℝ)+eval (r.map Nat.cast) t) := by
    induction r generalizing a with
    | nil => simp [eval]
    | cons v r ih =>
      rw [List.foldl_cons,List.map_cons,eval,List.length_cons,pow_succ,ih]
      push_cast
      ring
  have e := aux s 0
  rw [horner,e]
  push_cast
  field_simp
  ring

theorem switch_test (s : List ℕ) (p h : ℕ) (v : ℝ) (l : s.length = h+1) :
    eval (s.map Nat.cast) v = ((p:ℝ)+v)/2 ↔
    (horner s:ℝ) = 2^h*p + (2^h-1)*v := by
  rw [horner_eval,l,pow_succ]
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem switch_prefix (s : List ℕ) (p h : ℕ) (v : ℝ) (l : s.length = h+1)
    (e : (horner s:ℝ) = 2^h*p+(2^h-1)*v) (r : List ℝ) :
    eval (r++s.map Nat.cast) v = eval (r++[(p:ℝ)]) v := by
  rw [eval_append,eval_append,(switch_test s p h v l).mpr e]
  rfl

def steps (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | a::u => (x-a)::steps (x+a) u

theorem prescribed (x : ℝ) (u : List ℝ) : eval (steps x u) (x+u.sum) = x := by
  induction u generalizing x with
  | nil => simp [steps,eval]
  | cons a u ih =>
    rw [steps,eval,List.sum_cons,← add_assoc,ih]
    ring

theorem two_choices (x : ℝ) (u : List ℝ) :
    eval [x-u.sum] (x+u.sum) = eval (steps x u) (x+u.sum) := by
  rw [prescribed,eval,eval]
  ring

end Limit251
#print axioms Limit251.eval_gap
#print axioms Limit251.horner_eval
#print axioms Limit251.switch_prefix
#print axioms Limit251.two_choices
