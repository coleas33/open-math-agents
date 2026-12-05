import OMAStatements.S_oeis_a299286
import Mathlib

open OMA.S_oeis_a299286 PowerSeries

theorem Q_eq : ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) =
    1 - C 3 * X^1 + C 3 * X^2 - X^3 - X^4 + C 3 * X^5 - C 3 * X^6 + X^7 := by
  simp only [map_ofNat]
  ring

theorem R_eq : (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 :
    PowerSeries ℤ) = 1 + C 8 * X^1 + C 14 * X^2 + C 17 * X^3 + C 14 * X^4 + C 8 * X^5 + X^6 := by
  simp only [map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := by
  rw [Q_eq, R_eq]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C, coeff_one]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> simp [a]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [a]
    ring
