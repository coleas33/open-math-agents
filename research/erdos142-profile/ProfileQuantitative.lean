import ProfileIntegerBound

namespace ProfileQuantitative
open Real

private theorem variable_trim {N : ℕ} {r : ℝ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (count : ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 →
      RadixBoundOptimization.FiniteBound N (71/240-δ/2) (3*(8/δ^2)) r) :
    (N:ℝ) * exp (-ProfileCoefficient.natural (71/240) * sqrt (log N)) /
      (331776 * exp 1 * (1 + sqrt (log N))^3) ≤ r := by
  let t := sqrt (log (N:ℝ))
  let θ : ℝ := 71/240
  let δ : ℝ := 1/(12*(1+t))
  let b := θ-δ/2
  let c := sqrt (-log θ)
  let d := sqrt (-log b)
  have ht : 0 ≤ t := sqrt_nonneg _
  have hNlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast hN)
  have hs : 0 < 1+t := by linarith only [ht]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have invδ : δ*(12*(1+t)) = 1 := by dsimp [δ]; field_simp
  have δle : δ ≤ 1/12 := by nlinarith only [invδ, mul_nonneg hδ.le ht]
  have hb : 1/4 ≤ b := by dsimp [b,θ]; linarith only [δle]
  have hbpos : 0 < b := by linarith only [hb]
  have hbθ : b ≤ θ := by dsimp [b]; linarith only [hδ]
  have hθ : 0 < θ := by norm_num [θ]
  have hθ1 : θ < 1 := by norm_num [θ]
  have hbl : 0 < -log b := neg_pos.mpr (log_neg hbpos (hbθ.trans_lt hθ1))
  have hc2 : c^2 = -log θ := sq_sqrt (neg_nonneg.mpr (log_neg hθ hθ1).le)
  have hd2 : d^2 = -log b := sq_sqrt hbl.le
  have hcpos : 0 ≤ c := sqrt_nonneg _
  have hc : 1/2 ≤ c := by
    have hlog := log_le_sub_one_of_pos hθ
    change log θ ≤ 71/240-1 at hlog
    have hlo : (1/2:ℝ)^2 ≤ -log θ := by linarith only [hlog]
    exact (show (1/2:ℝ) ≤ sqrt ((1/2:ℝ)^2) by norm_num).trans (sqrt_le_sqrt hlo)
  have hcd : c ≤ d := sqrt_le_sqrt (neg_le_neg (log_le_log hbpos hbθ))
  have hratio : θ/b - 1 ≤ 2*δ := by
    have h : θ ≤ (2*δ+1)*b := by
      calc
        θ = b + 2*(δ*(1/4)) := by dsimp only [b]; ring
        _ ≤ b + 2*(δ*b) := by gcongr
        _ = _ := by ring
    linarith only [(div_le_iff₀ hbpos).2 h]
  have hdiff : d^2 - c^2 ≤ 2*δ := by
    rw [hd2, hc2]
    have h := log_le_sub_one_of_pos (div_pos hθ hbpos)
    rw [log_div hθ.ne' hbpos.ne'] at h
    linarith only [h,hratio]
  have hdc : d-c ≤ 2*δ := by
    nlinarith only [hdiff, mul_nonneg (sub_nonneg.mpr hcd)
      (show 0 ≤ d+c-1 by linarith only [hc,hcd])]
  have hcost : 2*d*t ≤ 2*c*t+1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hdc ht, invδ, hδ.le, ht]
  have hheight : 3*(8/δ^2) = 3456*(1+t)^2 := by
    dsimp [δ]
    field_simp
    ring
  have hB : 1 ≤ 3*(8/δ^2) := by rw [hheight]; nlinarith only [sq_nonneg t, ht]
  have old := RadixBoundOptimization.optimized hN hbpos (hbθ.trans_lt hθ1)
    hB hr (count δ hδ (by linarith only [δle]))
  change (N:ℝ)*b*exp (-2*sqrt ((-log b)*log N)) /
    (12*(3*(8/δ^2))*(1+sqrt (log N/(-log b)))) ≤ r at old
  rw [sqrt_mul hbl.le, sqrt_div hNlog, hheight] at old
  change (N:ℝ)*b*exp (-2*(d*t)) / (12*(3456*(1+t)^2)*(1+t/d)) ≤ r at old
  have hd : 0 < d := by linarith only [hc,hcd]
  have frac : t/d ≤ 2*t := by
    apply (div_le_iff₀ hd).2
    have half : (1/2:ℝ)*t ≤ d*t := mul_le_mul_of_nonneg_right (hc.trans hcd) ht
    linarith only [half, mul_comm d t]
  have hden : 12*(3456*(1+t)^2)*(1+t/d) ≤ 82944*(1+t)^3 := by
    calc
      _ ≤ 12*(3456*(1+t)^2)*(2*(1+t)) :=
        mul_le_mul_of_nonneg_left (by linarith only [frac]) (by positivity)
      _ = _ := by ring
  have raw := (div_le_iff₀ (by positivity : 0 < 12*(3456*(1+t)^2)*(1+t/d))).mp old
  have mass : (N:ℝ)*b*exp (-2*(d*t)) ≤ r*(82944*(1+t)^3) :=
    raw.trans (mul_le_mul_of_nonneg_left hden hr)
  have expbound : exp (-(2*c)*t) ≤ exp (-2*(d*t)) * exp 1 := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hcost])
  change (N:ℝ)*exp (-(2*c)*t)/(331776*exp 1*(1+t)^3) ≤ r
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ (N:ℝ)*(exp (-2*(d*t))*exp 1) := mul_le_mul_of_nonneg_left expbound (by positivity)
    _ ≤ (4*b)*((N:ℝ)*(exp (-2*(d*t))*exp 1)) := by
      exact le_mul_of_one_le_left (by positivity) (by linarith only [hb])
    _ = ((N:ℝ)*b*exp (-2*(d*t)))*(4*exp 1) := by ring
    _ ≤ (r*(82944*(1+t)^3))*(4*exp 1) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ = _ := by ring

/-- For every interval length the profile construction attains the
limiting coefficient with an explicit cubic loss in `1+√(log N)`. -/
theorem erdos_bound (N : ℕ) :
    (N:ℝ) * exp (-ProfileCoefficient.natural (71/240) * sqrt (log N)) /
      (331776 * exp 1 * (1 + sqrt (log N))^3) ≤
        (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) := by
  rw [Erdos142Work.maxCard_three_eq_rothNumberNat]
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · simp
  exact variable_trim hN (by positivity) (fun _ hd hd1 => ProfileIntegerBound.finite_bound hd hd1 N)

#print axioms erdos_bound

end ProfileQuantitative
