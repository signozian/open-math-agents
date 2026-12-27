import ProofTreeF

/-! Extra factors for the lower end of the rank bracket. -/
namespace Collision251.Lucas

set_option maxRecDepth 4096 in
theorem prime20411 : Nat.Prime 20411 :=
  certified 20411 6 (step Nat.prime_two (step prime5 (step prime13 (step prime157 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime80627 : Nat.Prime 80627 :=
  certified 80627 2 (step Nat.prime_two (step prime7 (step prime13 (step prime443 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime2097803 : Nat.Prime 2097803 :=
  certified 2097803 2 (step Nat.prime_two (step prime7 (step prime29 (step prime5167 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime4694531 : Nat.Prime 4694531 :=
  certified 4694531 2 (step Nat.prime_two (step prime5 (step prime23 (step prime20411 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime25437787 : Nat.Prime 25437787 :=
  certified 25437787 2 (step Nat.prime_two (step prime3 (step prime11 (step prime193 (step prime1997 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime28167187 : Nat.Prime 28167187 :=
  certified 28167187 2 (step Nat.prime_two (step prime3 (step prime4694531 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime60147743 : Nat.Prime 60147743 :=
  certified 60147743 5 (step Nat.prime_two (step prime373 (step prime80627 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime5443686419 : Nat.Prime 5443686419 :=
  certified 5443686419 2 (step Nat.prime_two (step prime107 (step prime25437787 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime621301041749289197 : Nat.Prime 621301041749289197 :=
  certified 621301041749289197 2 (step Nat.prime_two (step Nat.prime_two (step prime1231 (step prime2097803 (step prime60147743 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime920000000000000119 : Nat.Prime 920000000000000119 :=
  certified 920000000000000119 3 (step Nat.prime_two (step prime3 (step prime28167187 (step prime5443686419 nil)))) (by rfl)

end Collision251.Lucas
#print axioms Collision251.Lucas.prime920000000000000119
