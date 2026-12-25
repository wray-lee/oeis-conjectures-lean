import Proofs.QDivMain

open Polynomial Finset QDiv

example (Q : ℤ) (n : ℕ) : gb Q n 0 = 1 := gb_zero_right Q n
example : gb (2 : ℤ) 4 2 = 35 := by decide
#check @gb_mul_prod
#check @alt_dvd
#check @pos_dvd
#check @cigler_two_pow
#check @cigler_prime
#check @cigler_two_prime
#print axioms gb_mul_prod
#print axioms alt_dvd
#print axioms pos_dvd
#print axioms cigler_two_pow
#print axioms cigler_prime
#print axioms cigler_two_prime
