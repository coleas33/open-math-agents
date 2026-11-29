import Erdos142Work.Bounds
import Erdos142Work.RankinRecurrence
import Mathlib.Data.Nat.Log

namespace Erdos142Work

private theorem ternary_digitWidth_le (d : ℕ) : digitWidth 3 2 d ≤ 4^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [digitWidth, pow_succ]
    have hpos : 0 < (4:ℕ)^d := by positivity
    omega

/-- On the first three cubic logarithmic scales, the ternary digits 0 and 1
already supply a five-term-progression-free set with the required density. -/
theorem rankin_small_scale {N t : ℕ} (ht : 0 < t) (ht3 : t ≤ 3) (hN : 2 ≤ N)
    (hhi : Nat.log 2 N < (t+1)^3) :
    N ≤ 2^(12*t) * Set.IsAPOfLengthFree.maxCard 5 N := by
  let L := Nat.log 2 N
  let d := L / 2
  have hd : 2*d ≤ L := by dsimp [d]; omega
  have hw : digitWidth 3 2 d ≤ N := calc
    digitWidth 3 2 d ≤ 4^d := ternary_digitWidth_le d
    _ = 2^(2*d) := by rw [pow_mul]; rfl
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hd
    _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsize : 2^d ≤ Set.IsAPOfLengthFree.maxCard 5 N :=
    (prime_powers (p := 3) (k := 5) (by decide) (by decide) d).trans
      (maxCard_mono_interval (by decide) hw)
  change L < (t+1)^3 at hhi
  have hexp : L+1 ≤ 12*t+d := by
    dsimp [d]
    interval_cases t <;> norm_num at hhi ⊢ <;> omega
  calc
    N ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    _ ≤ 2^(12*t+d) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2^(12*t) * 2^d := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hsize

end Erdos142Work
