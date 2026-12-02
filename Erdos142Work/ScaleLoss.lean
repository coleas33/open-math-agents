import Erdos142Work.UpperTransfer
import Erdos142Work.BehrendTransfer
import Erdos142Work.RankinFive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Relative growth of progression-free extremal sets on geometric scales. -/
namespace Erdos142Work
open Finset Filter
open scoped Topology
local notation "r" => Set.IsAPOfLengthFree.maxCard

private theorem maxCard_at_one (k : ℕ) (hk : 2 ≤ k) : r k 1 = 1 := by
  obtain ⟨A,hA,_,hc⟩ := exists_maxCard_range hk 1
  have hle : A.card ≤ 1 := by simpa using card_le_card hA
  have hlo := maxCard_pow_le (m := 1) hk (by decide) 0
  simp at hlo
  omega

private theorem positive_card {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) : 0 < r k n := by
  have h := maxCard_mono_interval hk hn
  rwa [maxCard_at_one k hk] at h

/-- Logarithmic loss of density in passing from b^j to b^(j+1). -/
noncomputable def scaleLoss (k b j : ℕ) : ℝ :=
  Real.log b + Real.log (r k (b^j)) - Real.log (r k (b^(j+1)))

theorem scaleLoss_nonneg {k b : ℕ} (hk : 2 ≤ k) (hb : 1 < b) (j : ℕ) :
    0 ≤ scaleLoss k b j := by
  have h := maxCard_mul_scale k b (b^j) hk
  rw [← pow_succ'] at h
  have hpos : 0 < r k (b^(j+1)) := positive_card hk (pow_pos (by omega) _)
  have hlog := Real.log_le_log (by exact_mod_cast hpos) (show (r k (b^(j+1)):ℝ) ≤
    (b:ℝ)*(r k (b^j):ℝ) by exact_mod_cast h)
  rw [Real.log_mul (by positivity) (by exact_mod_cast (positive_card hk (pow_pos (by omega : 0 < b) j)).ne')] at hlog
  exact sub_nonneg.mpr hlog

theorem sum_scaleLoss {k : ℕ} (hk : 2 ≤ k) (b J : ℕ) :
    ∑ j ∈ range J, scaleLoss k b j = (J:ℝ)*Real.log b - Real.log (r k (b^J)) := by
  induction J with
  | zero => simp [maxCard_at_one k hk]
  | succ j ih =>
    rw [sum_range_succ,ih,scaleLoss]
    push_cast
    ring

/-- The scales at which at least epsilon of log density is lost in one dilation. -/
noncomputable def exceptionalScales (k b J : ℕ) (ε : ℝ) : Finset ℕ :=
  (range J).filter (fun j => ε ≤ scaleLoss k b j)

private theorem count_loss {k b : ℕ} (hk : 2 ≤ k) (hb : 1 < b) (J : ℕ) (ε : ℝ) :
    ((exceptionalScales k b J ε).card : ℝ)*ε ≤ (J:ℝ)*Real.log b - Real.log (r k (b^J)) := by
  rw [← sum_scaleLoss hk]
  calc
    _ = ∑ _j ∈ exceptionalScales k b J ε, ε := by simp
    _ ≤ ∑ j ∈ exceptionalScales k b J ε, scaleLoss k b j :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => scaleLoss_nonneg hk hb j)

/-- For k ≥ 5 the total loss over J successive dilations grows at most as the
cube root of J. This also bounds the number of scales with a fixed loss. -/
theorem sum_scaleLoss_rankin {k b : ℕ} (hk : 5 ≤ k) (hb : 1 < b) (J : ℕ) :
    (∑ j ∈ range J, scaleLoss k b j) ≤ (19/2:ℝ)*((J:ℝ)*Real.log b)^((3:ℝ)⁻¹) := by
  cases J with
  | zero => simp
  | succ J =>
    have hN : 2 ≤ b^(J+1) := (Nat.le_self_pow (by omega : J+1 ≠ 0) b).trans' hb
    have hc := rankin_lower_bound_refined hk hN
    have pos : (0:ℝ) < (b^(J+1):ℕ) := by exact_mod_cast (by omega : 0 < b^(J+1))
    have hlog := Real.log_le_log (mul_pos pos (Real.exp_pos _)) hc
    rw [Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    push_cast at hlog
    rw [Real.log_pow] at hlog
    push_cast at hlog
    rw [sum_scaleLoss (by omega : 2 ≤ k)]
    push_cast
    linarith only [hlog]

theorem exceptionalScales_bound {k b : ℕ} (hk : 5 ≤ k) (hb : 1 < b) (J : ℕ) (ε : ℝ) :
    ((exceptionalScales k b J ε).card : ℝ)*ε ≤ (19/2:ℝ)*((J:ℝ)*Real.log b)^((3:ℝ)⁻¹) := by
  have h := count_loss (by omega : 2 ≤ k) hb J ε
  rw [← sum_scaleLoss (by omega : 2 ≤ k)] at h
  exact h.trans (sum_scaleLoss_rankin hk hb J)


/-- The Behrend construction gives a square-root bound on the number of bad
scales for every k ≥ 3, including the three- and four-term problems. -/
theorem exceptionalScales_behrend_bound {k b : ℕ} (hk : 3 ≤ k) (hb : 1 < b) (J : ℕ) (ε : ℝ) :
    ((exceptionalScales k b J ε).card : ℝ)*ε ≤ 4*Real.sqrt ((J:ℝ)*Real.log b) := by
  have bp : 0 < b := by omega
  have hc := behrend_lower_bound hk (b^J)
  have pos : (0:ℝ) < (b^J:ℕ) := by exact_mod_cast pow_pos bp J
  have hlog := Real.log_le_log (mul_pos pos (Real.exp_pos _)) hc
  rw [Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  push_cast at hlog
  rw [Real.log_pow] at hlog
  linarith only [count_loss (by omega : 2 ≤ k) hb J ε,hlog]

/-- Loss at least ε is equivalent to growing by at most b·exp(−ε). -/
theorem le_scaleLoss_iff {k b : ℕ} (hk : 2 ≤ k) (hb : 1 < b) (j : ℕ) (ε : ℝ) :
    ε ≤ scaleLoss k b j ↔
      (r k (b^(j+1)) : ℝ) ≤ Real.exp (-ε) * b * (r k (b^j) : ℝ) := by
  have bpos : 0 < b := by omega
  have h₁ : (0 : ℝ) < r k (b^j) := by exact_mod_cast positive_card hk (pow_pos bpos _)
  have h₂ : (0 : ℝ) < r k (b^(j+1)) := by exact_mod_cast positive_card hk (pow_pos bpos _)
  rw [← Real.log_le_log_iff h₂ (by positivity), Real.log_mul (by positivity) h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  unfold scaleLoss
  constructor <;> intro h <;> linarith

/-- For each fixed b ≥ 2 and loss threshold ε > 0, the fraction of exceptional
indices in 0,…,J−1 tends to zero. The density is taken over exponent indices. -/
theorem exceptionalScales_density_zero {k b : ℕ} (hk : 3 ≤ k) (hb : 1 < b) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun J : ℕ => ((exceptionalScales k b J ε).card : ℝ) / J) atTop (𝓝 0) := by
  have lim : Tendsto (fun J : ℕ => (((J:ℝ)^(-(1/2:ℝ)))) ) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  let C : ℝ := 4 * Real.sqrt (Real.log b) / ε
  have hlim : Tendsto (fun J : ℕ => C * ((J:ℝ)^(-(1/2:ℝ)))) atTop (𝓝 0) := by
    simpa using lim.const_mul C
  apply squeeze_zero' (Filter.Eventually.of_forall fun J => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop 1] with J hJ
  have jp : (0:ℝ) < J := by exact_mod_cast hJ
  have h := exceptionalScales_behrend_bound hk hb J ε
  rw [Real.sqrt_mul jp.le] at h
  have h' := (le_div_iff₀ he).mpr h
  apply (div_le_iff₀ jp).mpr
  calc
    _ ≤ 4*(Real.sqrt J * Real.sqrt (Real.log b))/ε := h'
    _ = C * ((J:ℝ)^(-(1/2:ℝ))) * J := by
      rw [Real.sqrt_eq_rpow]
      have ha : (J:ℝ)^(-(1/2:ℝ)) * J = (J:ℝ)^(1/2:ℝ) := by
        nth_rw 2 [← Real.rpow_one (J:ℝ)]
        rw [← Real.rpow_add jp]
        norm_num
      rw [mul_assoc,ha]
      dsimp [C]
      ring

end Erdos142Work
