import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! The natural-log coefficient multiplies `√(log N)` in an exponential.
The EHPS normalization uses a power of two and `√(log₂ N)` instead.
The comparison areas are from EHPS (arXiv:2406.12290), the seven-polygon
construction (ReSparkOS, commit ba7f968a), and the profile construction
(caprest, commit 362d5d3c). -/
namespace ProfileCoefficient
open Real Filter
noncomputable section

def natural (θ : ℝ) := 2 * sqrt (-log θ)
def binary (θ : ℝ) := 2 * sqrt (logb 2 θ⁻¹)

private theorem binary_eq_div {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    binary θ = natural θ / sqrt (log 2) := by
  rw [binary, natural, logb, log_inv, sqrt_div (neg_nonneg.mpr (log_neg hθ hθ1).le)]
  ring

/-- An additive error in the binary coefficient rescales by `√(log 2)`
in the natural coefficient. -/
theorem binary_to_natural {θ x : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hx : 1 ≤ x) (ε : ℝ) :
    (2:ℝ)^(-(binary θ + ε) * sqrt (logb 2 x)) =
      exp (-(natural θ + ε * sqrt (log 2)) * sqrt (log x)) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), binary_eq_div hθ hθ1,
    logb, sqrt_div (log_nonneg hx)]
  congr 1
  set s := sqrt (log 2)
  have hs : s ≠ 0 := (sqrt_pos.2 (log_pos (by norm_num : (1:ℝ) < 2))).ne'
  have hs2 : s^2 = log 2 := sq_sqrt (log_nonneg (by norm_num))
  rw [← hs2]
  field_simp

/-- Transfer a family of eventual lower bounds with arbitrary positive error
to the conventional base-two normalization. -/
theorem eventual_base_two {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {u : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (N:ℝ) * exp (-(natural θ + ε) * sqrt (log N)) ≤ u N) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (N:ℝ) * (2:ℝ)^(-(binary θ + ε) * sqrt (logb 2 N)) ≤ u N := by
  intro ε hε
  have he := mul_pos hε (sqrt_pos.2 (log_pos (by norm_num : (1:ℝ) < 2)))
  filter_upwards [h _ he, eventually_ge_atTop (1:ℕ)] with N hN hn
  rwa [binary_to_natural hθ hθ1 (by exact_mod_cast hn)]

theorem area_gt_comparisons :
    (7/24:ℝ) < 17164320660371/58500000000000 ∧
    (17164320660371/58500000000000:ℝ) < 71/240 := by norm_num

private theorem natural_antitone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    natural b < natural a := by
  have hbpos := ha.trans hab
  have hlog := log_lt_log ha hab
  exact mul_lt_mul_of_pos_left
    (sqrt_lt_sqrt (neg_nonneg.mpr (log_neg hbpos hb).le) (neg_lt_neg hlog)) (by norm_num)

private theorem binary_antitone {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    binary b < binary a := by
  rw [binary_eq_div (ha.trans hab) hb, binary_eq_div ha (hab.trans hb)]
  exact div_lt_div_of_pos_right (natural_antitone ha hab hb)
    (sqrt_pos.2 (log_pos (by norm_num)))

theorem natural_comparisons :
    natural (71/240) < natural (17164320660371/58500000000000) ∧
    natural (17164320660371/58500000000000) < natural (7/24) :=
  ⟨natural_antitone (by norm_num) area_gt_comparisons.2 (by norm_num),
   natural_antitone (by norm_num) area_gt_comparisons.1 (by norm_num)⟩

theorem binary_comparisons :
    binary (71/240) < binary (17164320660371/58500000000000) ∧
    binary (17164320660371/58500000000000) < binary (7/24) :=
  ⟨binary_antitone (by norm_num) area_gt_comparisons.2 (by norm_num),
   binary_antitone (by norm_num) area_gt_comparisons.1 (by norm_num)⟩

end
end ProfileCoefficient
