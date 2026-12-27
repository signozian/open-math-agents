import PrimeTrees

/-!
Local Lucas certificates, evaluated as natural-number equalities.
Each factor refers to an earlier primality theorem. The finite data
can be regenerated from the stored JSON certificates.
-/
namespace Collision251.Lucas

set_option maxRecDepth 4096 in
theorem prime3 : Nat.Prime 3 :=
  certified 3 2 (step Nat.prime_two nil) (by rfl)

set_option maxRecDepth 4096 in
theorem prime5 : Nat.Prime 5 :=
  certified 5 2 (step Nat.prime_two (step Nat.prime_two nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime7 : Nat.Prime 7 :=
  certified 7 3 (step Nat.prime_two (step prime3 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime11 : Nat.Prime 11 :=
  certified 11 2 (step Nat.prime_two (step prime5 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime13 : Nat.Prime 13 :=
  certified 13 2 (step Nat.prime_two (step Nat.prime_two (step prime3 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime17 : Nat.Prime 17 :=
  certified 17 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime19 : Nat.Prime 19 :=
  certified 19 2 (step Nat.prime_two (step prime3 (step prime3 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime23 : Nat.Prime 23 :=
  certified 23 5 (step Nat.prime_two (step prime11 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime29 : Nat.Prime 29 :=
  certified 29 2 (step Nat.prime_two (step Nat.prime_two (step prime7 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime31 : Nat.Prime 31 :=
  certified 31 3 (step Nat.prime_two (step prime3 (step prime5 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime37 : Nat.Prime 37 :=
  certified 37 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime41 : Nat.Prime 41 :=
  certified 41 6 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime43 : Nat.Prime 43 :=
  certified 43 3 (step Nat.prime_two (step prime3 (step prime7 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime47 : Nat.Prime 47 :=
  certified 47 5 (step Nat.prime_two (step prime23 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime53 : Nat.Prime 53 :=
  certified 53 2 (step Nat.prime_two (step Nat.prime_two (step prime13 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime59 : Nat.Prime 59 :=
  certified 59 2 (step Nat.prime_two (step prime29 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime61 : Nat.Prime 61 :=
  certified 61 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime67 : Nat.Prime 67 :=
  certified 67 2 (step Nat.prime_two (step prime3 (step prime11 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime71 : Nat.Prime 71 :=
  certified 71 7 (step Nat.prime_two (step prime5 (step prime7 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime73 : Nat.Prime 73 :=
  certified 73 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime79 : Nat.Prime 79 :=
  certified 79 3 (step Nat.prime_two (step prime3 (step prime13 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime83 : Nat.Prime 83 :=
  certified 83 2 (step Nat.prime_two (step prime41 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime89 : Nat.Prime 89 :=
  certified 89 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime11 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime97 : Nat.Prime 97 :=
  certified 97 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime101 : Nat.Prime 101 :=
  certified 101 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime103 : Nat.Prime 103 :=
  certified 103 5 (step Nat.prime_two (step prime3 (step prime17 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime107 : Nat.Prime 107 :=
  certified 107 2 (step Nat.prime_two (step prime53 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime109 : Nat.Prime 109 :=
  certified 109 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime113 : Nat.Prime 113 :=
  certified 113 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime127 : Nat.Prime 127 :=
  certified 127 3 (step Nat.prime_two (step prime3 (step prime3 (step prime7 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime131 : Nat.Prime 131 :=
  certified 131 2 (step Nat.prime_two (step prime5 (step prime13 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime137 : Nat.Prime 137 :=
  certified 137 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime139 : Nat.Prime 139 :=
  certified 139 2 (step Nat.prime_two (step prime3 (step prime23 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime149 : Nat.Prime 149 :=
  certified 149 2 (step Nat.prime_two (step Nat.prime_two (step prime37 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime151 : Nat.Prime 151 :=
  certified 151 6 (step Nat.prime_two (step prime3 (step prime5 (step prime5 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime157 : Nat.Prime 157 :=
  certified 157 5 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime163 : Nat.Prime 163 :=
  certified 163 2 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime167 : Nat.Prime 167 :=
  certified 167 5 (step Nat.prime_two (step prime83 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime173 : Nat.Prime 173 :=
  certified 173 2 (step Nat.prime_two (step Nat.prime_two (step prime43 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime179 : Nat.Prime 179 :=
  certified 179 2 (step Nat.prime_two (step prime89 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime181 : Nat.Prime 181 :=
  certified 181 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime5 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime191 : Nat.Prime 191 :=
  certified 191 19 (step Nat.prime_two (step prime5 (step prime19 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime193 : Nat.Prime 193 :=
  certified 193 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime197 : Nat.Prime 197 :=
  certified 197 2 (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime7 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime199 : Nat.Prime 199 :=
  certified 199 3 (step Nat.prime_two (step prime3 (step prime3 (step prime11 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime211 : Nat.Prime 211 :=
  certified 211 2 (step Nat.prime_two (step prime3 (step prime5 (step prime7 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime223 : Nat.Prime 223 :=
  certified 223 3 (step Nat.prime_two (step prime3 (step prime37 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime227 : Nat.Prime 227 :=
  certified 227 2 (step Nat.prime_two (step prime113 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime229 : Nat.Prime 229 :=
  certified 229 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime19 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime233 : Nat.Prime 233 :=
  certified 233 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime239 : Nat.Prime 239 :=
  certified 239 7 (step Nat.prime_two (step prime7 (step prime17 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime241 : Nat.Prime 241 :=
  certified 241 7 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime251 : Nat.Prime 251 :=
  certified 251 6 (step Nat.prime_two (step prime5 (step prime5 (step prime5 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime257 : Nat.Prime 257 :=
  certified 257 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime263 : Nat.Prime 263 :=
  certified 263 5 (step Nat.prime_two (step prime131 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime269 : Nat.Prime 269 :=
  certified 269 2 (step Nat.prime_two (step Nat.prime_two (step prime67 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime271 : Nat.Prime 271 :=
  certified 271 6 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime5 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime277 : Nat.Prime 277 :=
  certified 277 5 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime281 : Nat.Prime 281 :=
  certified 281 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime283 : Nat.Prime 283 :=
  certified 283 3 (step Nat.prime_two (step prime3 (step prime47 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime293 : Nat.Prime 293 :=
  certified 293 2 (step Nat.prime_two (step Nat.prime_two (step prime73 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime307 : Nat.Prime 307 :=
  certified 307 5 (step Nat.prime_two (step prime3 (step prime3 (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime311 : Nat.Prime 311 :=
  certified 311 17 (step Nat.prime_two (step prime5 (step prime31 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime313 : Nat.Prime 313 :=
  certified 313 10 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime13 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime317 : Nat.Prime 317 :=
  certified 317 2 (step Nat.prime_two (step Nat.prime_two (step prime79 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime331 : Nat.Prime 331 :=
  certified 331 3 (step Nat.prime_two (step prime3 (step prime5 (step prime11 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime337 : Nat.Prime 337 :=
  certified 337 10 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime347 : Nat.Prime 347 :=
  certified 347 2 (step Nat.prime_two (step prime173 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime349 : Nat.Prime 349 :=
  certified 349 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime353 : Nat.Prime 353 :=
  certified 353 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime11 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime359 : Nat.Prime 359 :=
  certified 359 7 (step Nat.prime_two (step prime179 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime367 : Nat.Prime 367 :=
  certified 367 6 (step Nat.prime_two (step prime3 (step prime61 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime373 : Nat.Prime 373 :=
  certified 373 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime31 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime379 : Nat.Prime 379 :=
  certified 379 2 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime383 : Nat.Prime 383 :=
  certified 383 5 (step Nat.prime_two (step prime191 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime389 : Nat.Prime 389 :=
  certified 389 2 (step Nat.prime_two (step Nat.prime_two (step prime97 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime397 : Nat.Prime 397 :=
  certified 397 5 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime11 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime401 : Nat.Prime 401 :=
  certified 401 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime409 : Nat.Prime 409 :=
  certified 409 21 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime419 : Nat.Prime 419 :=
  certified 419 2 (step Nat.prime_two (step prime11 (step prime19 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime421 : Nat.Prime 421 :=
  certified 421 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime431 : Nat.Prime 431 :=
  certified 431 7 (step Nat.prime_two (step prime5 (step prime43 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime433 : Nat.Prime 433 :=
  certified 433 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime439 : Nat.Prime 439 :=
  certified 439 15 (step Nat.prime_two (step prime3 (step prime73 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime443 : Nat.Prime 443 :=
  certified 443 2 (step Nat.prime_two (step prime13 (step prime17 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime449 : Nat.Prime 449 :=
  certified 449 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime7 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime457 : Nat.Prime 457 :=
  certified 457 13 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime19 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime461 : Nat.Prime 461 :=
  certified 461 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime463 : Nat.Prime 463 :=
  certified 463 3 (step Nat.prime_two (step prime3 (step prime7 (step prime11 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime467 : Nat.Prime 467 :=
  certified 467 2 (step Nat.prime_two (step prime233 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime479 : Nat.Prime 479 :=
  certified 479 13 (step Nat.prime_two (step prime239 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime487 : Nat.Prime 487 :=
  certified 487 3 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 (step prime3 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime491 : Nat.Prime 491 :=
  certified 491 2 (step Nat.prime_two (step prime5 (step prime7 (step prime7 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime499 : Nat.Prime 499 :=
  certified 499 7 (step Nat.prime_two (step prime3 (step prime83 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime503 : Nat.Prime 503 :=
  certified 503 5 (step Nat.prime_two (step prime251 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime509 : Nat.Prime 509 :=
  certified 509 2 (step Nat.prime_two (step Nat.prime_two (step prime127 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime521 : Nat.Prime 521 :=
  certified 521 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime13 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime523 : Nat.Prime 523 :=
  certified 523 2 (step Nat.prime_two (step prime3 (step prime3 (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime541 : Nat.Prime 541 :=
  certified 541 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime5 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime547 : Nat.Prime 547 :=
  certified 547 2 (step Nat.prime_two (step prime3 (step prime7 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime557 : Nat.Prime 557 :=
  certified 557 2 (step Nat.prime_two (step Nat.prime_two (step prime139 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime563 : Nat.Prime 563 :=
  certified 563 2 (step Nat.prime_two (step prime281 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime569 : Nat.Prime 569 :=
  certified 569 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime71 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime571 : Nat.Prime 571 :=
  certified 571 3 (step Nat.prime_two (step prime3 (step prime5 (step prime19 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime577 : Nat.Prime 577 :=
  certified 577 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime587 : Nat.Prime 587 :=
  certified 587 2 (step Nat.prime_two (step prime293 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime593 : Nat.Prime 593 :=
  certified 593 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime37 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime599 : Nat.Prime 599 :=
  certified 599 7 (step Nat.prime_two (step prime13 (step prime23 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime601 : Nat.Prime 601 :=
  certified 601 7 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime5 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime607 : Nat.Prime 607 :=
  certified 607 3 (step Nat.prime_two (step prime3 (step prime101 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime613 : Nat.Prime 613 :=
  certified 613 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime617 : Nat.Prime 617 :=
  certified 617 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime11 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime619 : Nat.Prime 619 :=
  certified 619 2 (step Nat.prime_two (step prime3 (step prime103 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime631 : Nat.Prime 631 :=
  certified 631 3 (step Nat.prime_two (step prime3 (step prime3 (step prime5 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime641 : Nat.Prime 641 :=
  certified 641 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime643 : Nat.Prime 643 :=
  certified 643 11 (step Nat.prime_two (step prime3 (step prime107 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime647 : Nat.Prime 647 :=
  certified 647 5 (step Nat.prime_two (step prime17 (step prime19 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime653 : Nat.Prime 653 :=
  certified 653 2 (step Nat.prime_two (step Nat.prime_two (step prime163 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime659 : Nat.Prime 659 :=
  certified 659 2 (step Nat.prime_two (step prime7 (step prime47 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime661 : Nat.Prime 661 :=
  certified 661 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime11 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime673 : Nat.Prime 673 :=
  certified 673 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime677 : Nat.Prime 677 :=
  certified 677 2 (step Nat.prime_two (step Nat.prime_two (step prime13 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime683 : Nat.Prime 683 :=
  certified 683 5 (step Nat.prime_two (step prime11 (step prime31 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime691 : Nat.Prime 691 :=
  certified 691 3 (step Nat.prime_two (step prime3 (step prime5 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime701 : Nat.Prime 701 :=
  certified 701 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime709 : Nat.Prime 709 :=
  certified 709 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime59 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime719 : Nat.Prime 719 :=
  certified 719 11 (step Nat.prime_two (step prime359 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime727 : Nat.Prime 727 :=
  certified 727 5 (step Nat.prime_two (step prime3 (step prime11 (step prime11 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime733 : Nat.Prime 733 :=
  certified 733 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime61 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime739 : Nat.Prime 739 :=
  certified 739 3 (step Nat.prime_two (step prime3 (step prime3 (step prime41 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime743 : Nat.Prime 743 :=
  certified 743 5 (step Nat.prime_two (step prime7 (step prime53 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime751 : Nat.Prime 751 :=
  certified 751 3 (step Nat.prime_two (step prime3 (step prime5 (step prime5 (step prime5 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime757 : Nat.Prime 757 :=
  certified 757 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime7 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime761 : Nat.Prime 761 :=
  certified 761 6 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime19 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime769 : Nat.Prime 769 :=
  certified 769 11 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 nil))))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime773 : Nat.Prime 773 :=
  certified 773 2 (step Nat.prime_two (step Nat.prime_two (step prime193 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime787 : Nat.Prime 787 :=
  certified 787 2 (step Nat.prime_two (step prime3 (step prime131 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime797 : Nat.Prime 797 :=
  certified 797 2 (step Nat.prime_two (step Nat.prime_two (step prime199 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime809 : Nat.Prime 809 :=
  certified 809 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime101 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime811 : Nat.Prime 811 :=
  certified 811 3 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 (step prime5 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime821 : Nat.Prime 821 :=
  certified 821 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime41 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime823 : Nat.Prime 823 :=
  certified 823 3 (step Nat.prime_two (step prime3 (step prime137 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime827 : Nat.Prime 827 :=
  certified 827 2 (step Nat.prime_two (step prime7 (step prime59 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime829 : Nat.Prime 829 :=
  certified 829 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime23 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime839 : Nat.Prime 839 :=
  certified 839 11 (step Nat.prime_two (step prime419 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime853 : Nat.Prime 853 :=
  certified 853 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime71 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime857 : Nat.Prime 857 :=
  certified 857 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime107 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime859 : Nat.Prime 859 :=
  certified 859 2 (step Nat.prime_two (step prime3 (step prime11 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime863 : Nat.Prime 863 :=
  certified 863 5 (step Nat.prime_two (step prime431 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime877 : Nat.Prime 877 :=
  certified 877 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime73 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime881 : Nat.Prime 881 :=
  certified 881 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime11 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime883 : Nat.Prime 883 :=
  certified 883 2 (step Nat.prime_two (step prime3 (step prime3 (step prime7 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime887 : Nat.Prime 887 :=
  certified 887 5 (step Nat.prime_two (step prime443 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime907 : Nat.Prime 907 :=
  certified 907 2 (step Nat.prime_two (step prime3 (step prime151 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime911 : Nat.Prime 911 :=
  certified 911 17 (step Nat.prime_two (step prime5 (step prime7 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime919 : Nat.Prime 919 :=
  certified 919 7 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime929 : Nat.Prime 929 :=
  certified 929 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime29 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime937 : Nat.Prime 937 :=
  certified 937 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime13 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime941 : Nat.Prime 941 :=
  certified 941 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime47 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime947 : Nat.Prime 947 :=
  certified 947 2 (step Nat.prime_two (step prime11 (step prime43 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime953 : Nat.Prime 953 :=
  certified 953 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime967 : Nat.Prime 967 :=
  certified 967 5 (step Nat.prime_two (step prime3 (step prime7 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime971 : Nat.Prime 971 :=
  certified 971 6 (step Nat.prime_two (step prime5 (step prime97 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime977 : Nat.Prime 977 :=
  certified 977 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime61 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime983 : Nat.Prime 983 :=
  certified 983 5 (step Nat.prime_two (step prime491 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime991 : Nat.Prime 991 :=
  certified 991 6 (step Nat.prime_two (step prime3 (step prime3 (step prime5 (step prime11 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime997 : Nat.Prime 997 :=
  certified 997 7 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime83 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1013 : Nat.Prime 1013 :=
  certified 1013 3 (step Nat.prime_two (step Nat.prime_two (step prime11 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1019 : Nat.Prime 1019 :=
  certified 1019 2 (step Nat.prime_two (step prime509 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1021 : Nat.Prime 1021 :=
  certified 1021 10 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1031 : Nat.Prime 1031 :=
  certified 1031 14 (step Nat.prime_two (step prime5 (step prime103 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1033 : Nat.Prime 1033 :=
  certified 1033 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime43 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1039 : Nat.Prime 1039 :=
  certified 1039 3 (step Nat.prime_two (step prime3 (step prime173 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1049 : Nat.Prime 1049 :=
  certified 1049 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime131 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1051 : Nat.Prime 1051 :=
  certified 1051 7 (step Nat.prime_two (step prime3 (step prime5 (step prime5 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1061 : Nat.Prime 1061 :=
  certified 1061 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime53 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1063 : Nat.Prime 1063 :=
  certified 1063 3 (step Nat.prime_two (step prime3 (step prime3 (step prime59 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1069 : Nat.Prime 1069 :=
  certified 1069 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime89 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1087 : Nat.Prime 1087 :=
  certified 1087 3 (step Nat.prime_two (step prime3 (step prime181 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1091 : Nat.Prime 1091 :=
  certified 1091 2 (step Nat.prime_two (step prime5 (step prime109 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1093 : Nat.Prime 1093 :=
  certified 1093 5 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 (step prime13 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1097 : Nat.Prime 1097 :=
  certified 1097 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime137 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1103 : Nat.Prime 1103 :=
  certified 1103 5 (step Nat.prime_two (step prime19 (step prime29 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1109 : Nat.Prime 1109 :=
  certified 1109 2 (step Nat.prime_two (step Nat.prime_two (step prime277 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1117 : Nat.Prime 1117 :=
  certified 1117 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime31 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1123 : Nat.Prime 1123 :=
  certified 1123 2 (step Nat.prime_two (step prime3 (step prime11 (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1129 : Nat.Prime 1129 :=
  certified 1129 11 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime47 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1151 : Nat.Prime 1151 :=
  certified 1151 17 (step Nat.prime_two (step prime5 (step prime5 (step prime23 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1153 : Nat.Prime 1153 :=
  certified 1153 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 nil))))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1163 : Nat.Prime 1163 :=
  certified 1163 5 (step Nat.prime_two (step prime7 (step prime83 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1171 : Nat.Prime 1171 :=
  certified 1171 2 (step Nat.prime_two (step prime3 (step prime3 (step prime5 (step prime13 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1181 : Nat.Prime 1181 :=
  certified 1181 7 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime59 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1187 : Nat.Prime 1187 :=
  certified 1187 2 (step Nat.prime_two (step prime593 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1193 : Nat.Prime 1193 :=
  certified 1193 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime149 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1201 : Nat.Prime 1201 :=
  certified 1201 11 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime5 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1213 : Nat.Prime 1213 :=
  certified 1213 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime101 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1217 : Nat.Prime 1217 :=
  certified 1217 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime19 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1223 : Nat.Prime 1223 :=
  certified 1223 5 (step Nat.prime_two (step prime13 (step prime47 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1229 : Nat.Prime 1229 :=
  certified 1229 2 (step Nat.prime_two (step Nat.prime_two (step prime307 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1231 : Nat.Prime 1231 :=
  certified 1231 3 (step Nat.prime_two (step prime3 (step prime5 (step prime41 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1237 : Nat.Prime 1237 :=
  certified 1237 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime103 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1249 : Nat.Prime 1249 :=
  certified 1249 7 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime13 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1259 : Nat.Prime 1259 :=
  certified 1259 2 (step Nat.prime_two (step prime17 (step prime37 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1277 : Nat.Prime 1277 :=
  certified 1277 2 (step Nat.prime_two (step Nat.prime_two (step prime11 (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1279 : Nat.Prime 1279 :=
  certified 1279 3 (step Nat.prime_two (step prime3 (step prime3 (step prime71 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1283 : Nat.Prime 1283 :=
  certified 1283 2 (step Nat.prime_two (step prime641 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1289 : Nat.Prime 1289 :=
  certified 1289 6 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime23 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1291 : Nat.Prime 1291 :=
  certified 1291 2 (step Nat.prime_two (step prime3 (step prime5 (step prime43 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1297 : Nat.Prime 1297 :=
  certified 1297 10 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1301 : Nat.Prime 1301 :=
  certified 1301 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 (step prime13 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1303 : Nat.Prime 1303 :=
  certified 1303 6 (step Nat.prime_two (step prime3 (step prime7 (step prime31 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1307 : Nat.Prime 1307 :=
  certified 1307 2 (step Nat.prime_two (step prime653 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1319 : Nat.Prime 1319 :=
  certified 1319 13 (step Nat.prime_two (step prime659 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1321 : Nat.Prime 1321 :=
  certified 1321 13 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime11 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1327 : Nat.Prime 1327 :=
  certified 1327 3 (step Nat.prime_two (step prime3 (step prime13 (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1361 : Nat.Prime 1361 :=
  certified 1361 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime17 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1367 : Nat.Prime 1367 :=
  certified 1367 5 (step Nat.prime_two (step prime683 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1373 : Nat.Prime 1373 :=
  certified 1373 2 (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime7 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1381 : Nat.Prime 1381 :=
  certified 1381 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime23 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1399 : Nat.Prime 1399 :=
  certified 1399 13 (step Nat.prime_two (step prime3 (step prime233 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1409 : Nat.Prime 1409 :=
  certified 1409 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime11 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1423 : Nat.Prime 1423 :=
  certified 1423 3 (step Nat.prime_two (step prime3 (step prime3 (step prime79 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1427 : Nat.Prime 1427 :=
  certified 1427 2 (step Nat.prime_two (step prime23 (step prime31 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1429 : Nat.Prime 1429 :=
  certified 1429 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1433 : Nat.Prime 1433 :=
  certified 1433 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime179 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1439 : Nat.Prime 1439 :=
  certified 1439 7 (step Nat.prime_two (step prime719 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1447 : Nat.Prime 1447 :=
  certified 1447 3 (step Nat.prime_two (step prime3 (step prime241 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1451 : Nat.Prime 1451 :=
  certified 1451 2 (step Nat.prime_two (step prime5 (step prime5 (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1453 : Nat.Prime 1453 :=
  certified 1453 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime11 (step prime11 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1459 : Nat.Prime 1459 :=
  certified 1459 3 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 (step prime3 (step prime3 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1471 : Nat.Prime 1471 :=
  certified 1471 6 (step Nat.prime_two (step prime3 (step prime5 (step prime7 (step prime7 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1481 : Nat.Prime 1481 :=
  certified 1481 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime37 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1483 : Nat.Prime 1483 :=
  certified 1483 2 (step Nat.prime_two (step prime3 (step prime13 (step prime19 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1487 : Nat.Prime 1487 :=
  certified 1487 5 (step Nat.prime_two (step prime743 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1489 : Nat.Prime 1489 :=
  certified 1489 14 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime31 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1493 : Nat.Prime 1493 :=
  certified 1493 2 (step Nat.prime_two (step Nat.prime_two (step prime373 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1499 : Nat.Prime 1499 :=
  certified 1499 2 (step Nat.prime_two (step prime7 (step prime107 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1511 : Nat.Prime 1511 :=
  certified 1511 11 (step Nat.prime_two (step prime5 (step prime151 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1523 : Nat.Prime 1523 :=
  certified 1523 2 (step Nat.prime_two (step prime761 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1531 : Nat.Prime 1531 :=
  certified 1531 2 (step Nat.prime_two (step prime3 (step prime3 (step prime5 (step prime17 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1543 : Nat.Prime 1543 :=
  certified 1543 5 (step Nat.prime_two (step prime3 (step prime257 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1549 : Nat.Prime 1549 :=
  certified 1549 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime43 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1553 : Nat.Prime 1553 :=
  certified 1553 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime97 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1559 : Nat.Prime 1559 :=
  certified 1559 19 (step Nat.prime_two (step prime19 (step prime41 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1567 : Nat.Prime 1567 :=
  certified 1567 3 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime29 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1571 : Nat.Prime 1571 :=
  certified 1571 2 (step Nat.prime_two (step prime5 (step prime157 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1579 : Nat.Prime 1579 :=
  certified 1579 3 (step Nat.prime_two (step prime3 (step prime263 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1583 : Nat.Prime 1583 :=
  certified 1583 5 (step Nat.prime_two (step prime7 (step prime113 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1597 : Nat.Prime 1597 :=
  certified 1597 11 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 (step prime19 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1601 : Nat.Prime 1601 :=
  certified 1601 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1607 : Nat.Prime 1607 :=
  certified 1607 5 (step Nat.prime_two (step prime11 (step prime73 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1609 : Nat.Prime 1609 :=
  certified 1609 7 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime67 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1613 : Nat.Prime 1613 :=
  certified 1613 3 (step Nat.prime_two (step Nat.prime_two (step prime13 (step prime31 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1619 : Nat.Prime 1619 :=
  certified 1619 2 (step Nat.prime_two (step prime809 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1621 : Nat.Prime 1621 :=
  certified 1621 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime3 (step prime5 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1627 : Nat.Prime 1627 :=
  certified 1627 3 (step Nat.prime_two (step prime3 (step prime271 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1637 : Nat.Prime 1637 :=
  certified 1637 2 (step Nat.prime_two (step Nat.prime_two (step prime409 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1657 : Nat.Prime 1657 :=
  certified 1657 11 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime23 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1663 : Nat.Prime 1663 :=
  certified 1663 3 (step Nat.prime_two (step prime3 (step prime277 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1667 : Nat.Prime 1667 :=
  certified 1667 2 (step Nat.prime_two (step prime7 (step prime7 (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1669 : Nat.Prime 1669 :=
  certified 1669 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime139 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1697 : Nat.Prime 1697 :=
  certified 1697 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime53 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1699 : Nat.Prime 1699 :=
  certified 1699 3 (step Nat.prime_two (step prime3 (step prime283 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1709 : Nat.Prime 1709 :=
  certified 1709 3 (step Nat.prime_two (step Nat.prime_two (step prime7 (step prime61 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1721 : Nat.Prime 1721 :=
  certified 1721 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime43 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1723 : Nat.Prime 1723 :=
  certified 1723 3 (step Nat.prime_two (step prime3 (step prime7 (step prime41 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1733 : Nat.Prime 1733 :=
  certified 1733 2 (step Nat.prime_two (step Nat.prime_two (step prime433 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1741 : Nat.Prime 1741 :=
  certified 1741 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime29 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1747 : Nat.Prime 1747 :=
  certified 1747 2 (step Nat.prime_two (step prime3 (step prime3 (step prime97 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1753 : Nat.Prime 1753 :=
  certified 1753 7 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime73 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1759 : Nat.Prime 1759 :=
  certified 1759 6 (step Nat.prime_two (step prime3 (step prime293 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1777 : Nat.Prime 1777 :=
  certified 1777 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime37 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1787 : Nat.Prime 1787 :=
  certified 1787 2 (step Nat.prime_two (step prime19 (step prime47 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1789 : Nat.Prime 1789 :=
  certified 1789 6 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime149 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1801 : Nat.Prime 1801 :=
  certified 1801 11 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime5 (step prime5 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1811 : Nat.Prime 1811 :=
  certified 1811 6 (step Nat.prime_two (step prime5 (step prime181 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1823 : Nat.Prime 1823 :=
  certified 1823 5 (step Nat.prime_two (step prime911 nil)) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1831 : Nat.Prime 1831 :=
  certified 1831 3 (step Nat.prime_two (step prime3 (step prime5 (step prime61 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1847 : Nat.Prime 1847 :=
  certified 1847 5 (step Nat.prime_two (step prime13 (step prime71 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1861 : Nat.Prime 1861 :=
  certified 1861 2 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime5 (step prime31 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1867 : Nat.Prime 1867 :=
  certified 1867 2 (step Nat.prime_two (step prime3 (step prime311 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1871 : Nat.Prime 1871 :=
  certified 1871 14 (step Nat.prime_two (step prime5 (step prime11 (step prime17 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1873 : Nat.Prime 1873 :=
  certified 1873 10 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime13 nil))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1879 : Nat.Prime 1879 :=
  certified 1879 6 (step Nat.prime_two (step prime3 (step prime313 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1889 : Nat.Prime 1889 :=
  certified 1889 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime59 nil)))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1901 : Nat.Prime 1901 :=
  certified 1901 2 (step Nat.prime_two (step Nat.prime_two (step prime5 (step prime5 (step prime19 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1913 : Nat.Prime 1913 :=
  certified 1913 3 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime239 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1931 : Nat.Prime 1931 :=
  certified 1931 2 (step Nat.prime_two (step prime5 (step prime193 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1933 : Nat.Prime 1933 :=
  certified 1933 5 (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime7 (step prime23 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1949 : Nat.Prime 1949 :=
  certified 1949 2 (step Nat.prime_two (step Nat.prime_two (step prime487 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1973 : Nat.Prime 1973 :=
  certified 1973 2 (step Nat.prime_two (step Nat.prime_two (step prime17 (step prime29 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1979 : Nat.Prime 1979 :=
  certified 1979 2 (step Nat.prime_two (step prime23 (step prime43 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1987 : Nat.Prime 1987 :=
  certified 1987 2 (step Nat.prime_two (step prime3 (step prime331 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1993 : Nat.Prime 1993 :=
  certified 1993 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime83 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1997 : Nat.Prime 1997 :=
  certified 1997 2 (step Nat.prime_two (step Nat.prime_two (step prime499 nil))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime1999 : Nat.Prime 1999 :=
  certified 1999 3 (step Nat.prime_two (step prime3 (step prime3 (step prime3 (step prime37 nil))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime2003 : Nat.Prime 2003 :=
  certified 2003 5 (step Nat.prime_two (step prime7 (step prime11 (step prime13 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime2011 : Nat.Prime 2011 :=
  certified 2011 3 (step Nat.prime_two (step prime3 (step prime5 (step prime67 nil)))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime2017 : Nat.Prime 2017 :=
  certified 2017 5 (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step Nat.prime_two (step prime3 (step prime3 (step prime7 nil)))))))) (by rfl)

set_option maxRecDepth 4096 in
theorem prime2027 : Nat.Prime 2027 :=
  certified 2027 2 (step Nat.prime_two (step prime1013 nil)) (by rfl)

end Collision251.Lucas
#print axioms Collision251.Lucas.prime2027
