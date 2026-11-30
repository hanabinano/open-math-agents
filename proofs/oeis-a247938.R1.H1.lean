import OMAReductions.R_oeis_a247938_R1
import Mathlib

open OMA.S_oeis_a247938 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a247938_R1.H1 := by
  change ratio 5 = 135 / 128
  unfold ratio prime
  rw [Nat.nth_prime_four_eq_eleven]
  have h23 : Nat.Prime 23 := by decide
  have h89 : Nat.Prime 89 := by decide
  have hfac : (2 : ℕ) ^ 11 - 1 = 23 * 89 := by norm_num
  have hcop : Nat.Coprime 23 89 := by decide
  have hsig : sigma 1 (23 * 89) = 24 * 90 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    have h1 : sigma 1 23 = 24 := by
      calc
        sigma 1 23 = sigma 1 (23 ^ 1) := by rw [pow_one]
        _ = ∑ k ∈ Finset.range 2, 23 ^ k := sigma_one_apply_prime_pow h23
        _ = 24 := by simp
    have h2 : sigma 1 89 = 90 := by
      calc
        sigma 1 89 = sigma 1 (89 ^ 1) := by rw [pow_one]
        _ = ∑ k ∈ Finset.range 2, 89 ^ k := sigma_one_apply_prime_pow h89
        _ = 90 := by simp
    rw [h1, h2]
  rw [hfac, hsig]
  norm_num
