import ProfileCoefficient

namespace ProfileLimit
open Filter Real

/-- A trim may depend on the coefficient error. Once chosen, it is fixed for the
entire eventual estimate, even if the onset of the bound depends on the trim. -/
theorem remove_trim {u : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∀ e > 0, ∀ᶠ N : ℕ in atTop,
      (N:ℝ) * exp (-(ProfileCoefficient.natural (71/240-δ/2)+e) * sqrt (log N)) ≤ u N)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) * exp (-(ProfileCoefficient.natural (71/240)+ε) *
      sqrt (log N)) ≤ u N := by
  let f (d : ℝ) := ProfileCoefficient.natural (71/240-d/2)
  have hc : ContinuousAt f 0 := by
    dsimp [f, ProfileCoefficient.natural]
    fun_prop (disch := norm_num)
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  let δ := min (1/6 : ℝ) (η/2)
  have hd : 0 < δ := lt_min (by norm_num) (half_pos hη)
  have hsmall : δ ≤ 1/3 := (min_le_left _ _).trans (by norm_num)
  have hnear : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]
    exact (min_le_right _ _).trans_lt (half_lt_self hη)
  have hdist := hclose hnear
  rw [Real.dist_eq] at hdist
  have hdiff := (abs_lt.mp hdist).2
  have hf0 : f 0 = ProfileCoefficient.natural (71/240) := by simp [f]
  rw [hf0] at hdiff
  filter_upwards [h δ hd hsmall (ε/2) (half_pos he)] with N hn
  apply le_trans _ hn
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  change -(ProfileCoefficient.natural (71/240)+ε) ≤ -(f δ+ε/2)
  linarith

end ProfileLimit
