import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Converting the binary-scale loss in the adaptive Rankin construction to natural logarithms. -/
namespace Erdos142Work

/-- The factor from converting log base two is small enough for coefficient 19/2. -/
theorem adaptive_real_loss_sharp {t N : ℕ} (hN : 2 ≤ N) (h : (2 : ℕ)^(t^3) ≤ N) :
    (2 : ℝ)^(12*t) ≤ Real.exp ((19/2 : ℝ)*(Real.log N)^((3 : ℝ)⁻¹)) := by
  have hr : (2 : ℝ)^(t^3) ≤ N := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  push_cast at hl
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsmall : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hsq : (Real.log 2)^2 ≤ (7/10 : ℝ)^2 := by gcongr
  have hcoef : (24/19 : ℝ)^3 * (Real.log 2)^2 ≤ 1 := by linarith
  have hroot : (24/19 : ℝ) * t * Real.log 2 ≤ (Real.log N)^((3 : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (Real.log_nonneg hN') (by norm_num)).mpr
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ = (t : ℝ)^3 * (((24/19 : ℝ)^3 * (Real.log 2)^2) * Real.log 2) := by ring
      _ ≤ (t : ℝ)^3 * (1 * Real.log 2) := by gcongr
      _ ≤ Real.log N := by simpa using hl
  nth_rw 1 [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith

/-- The simpler integer coefficient 10 also bounds the binary-scale loss. -/
theorem adaptive_real_loss {t N : ℕ} (hN : 2 ≤ N) (h : (2 : ℕ)^(t^3) ≤ N) :
    (2 : ℝ)^(12*t) ≤ Real.exp (10*(Real.log N)^((3 : ℝ)⁻¹)) := by
  apply (adaptive_real_loss_sharp hN h).trans
  apply Real.exp_le_exp.mpr
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Real.log_nonneg hN') _)

end Erdos142Work
