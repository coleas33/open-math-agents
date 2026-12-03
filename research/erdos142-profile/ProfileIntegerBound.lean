import ProfileMass
import ProfileLimit
import HeavyHeightSlice
import RadixBoundOptimization
import Erdos142Work.BehrendTransfer

/-! Lower bound on the integer progression-free extremal function obtained
from caprest's profile geometry and ReSparkOS's integer transfer. -/
namespace ProfileIntegerBound
open Filter Real

/-- With fixed positive trim, the height cost is uniform in N and in the
radix parameters. Its dependence on the trim is explicit. -/
theorem finite_bound {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/3) (N : ℕ) :
    RadixBoundOptimization.FiniteBound N (71/240-δ/2) (3*(8/δ^2)) (rothNumberNat N : ℝ) := by
  let K := 8/δ^2
  have hsq : 0 < δ^2 := sq_pos_of_pos hd
  have hsq1 : δ^2 ≤ 1 := by
    calc
      δ^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hd.le (by linarith) 2
      _ = 1 := by norm_num
  have hK : 8 ≤ K := (le_div_iff₀ hsq).2 (by linarith)
  have htrim : 8 ≤ K*δ^2 := by simp [K, hsq.ne']
  obtain ⟨hT, hh, bound, gain⟩ := ProfileTileAdapter.admissible hd hK htrim
  intro k M J _ hM room cap
  change 2*(M:ℝ)^2*k*(3*K) < J at cap
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hK0 : 0 ≤ K := by linarith
  have hJ : (0:ℝ) < J := lt_of_le_of_lt (by positivity) cap
  have cap' : (k:ℝ)*(3*K) < (J:ℝ)/(2*(M:ℝ)^2) := by
    apply (lt_div_iff₀ (by positivity)).2
    linarith only [cap]
  have count := HeavyHeightSlice.radix_tile_bound hT hh bound gain hM room
    (by exact_mod_cast hJ : 0 < J) cap'
  exact (mul_le_mul_of_nonneg_left (ProfileMass.tile_mass_lower k hd hd1)
    (Nat.cast_nonneg N)).trans count

theorem fixed_trim {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/3) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) * exp (-(ProfileCoefficient.natural (71/240-δ/2)+ε) *
      sqrt (log N)) ≤ (rothNumberNat N : ℝ) := by
  have hB : 1 ≤ 3*(8/δ^2) := by
    rw [mul_div_assoc' 3 8]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).2
    have hsq := pow_le_pow_left₀ hd.le (by linarith : δ ≤ 1) 2
    linarith
  exact RadixBoundOptimization.eventually_leading (by linarith) (by linarith)
    hB (fun N => by positivity) (fun N _ => finite_bound hd hd1 N) he

/-- Leading coefficient in the natural logarithm normalization. -/
theorem leading_integer_bound (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) * exp (-(ProfileCoefficient.natural (71/240)+ε) *
      sqrt (log N)) ≤ (rothNumberNat N : ℝ) :=
  ProfileLimit.remove_trim (fun _ hδ h₁ => fixed_trim hδ h₁) ε he

/-- In the EHPS base-two normalization and the extremal function of Erdős #142. -/
theorem leading_erdos_bound (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) * (2:ℝ)^(-(ProfileCoefficient.binary (71/240)+ε) *
      sqrt (logb 2 N)) ≤ (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) := by
  simpa only [Erdos142Work.maxCard_three_eq_rothNumberNat] using
    ProfileCoefficient.eventual_base_two (by norm_num : (0:ℝ) < 71/240)
      (by norm_num : (71/240:ℝ) < 1) leading_integer_bound ε he

#print axioms leading_integer_bound
#print axioms leading_erdos_bound

end ProfileIntegerBound
