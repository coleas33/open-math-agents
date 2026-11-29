import Erdos142Work.RankinScales
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log

/-! An all-interval lower bound for the five-term progression extremal function.
The loss is exponential in the cube root of the binary logarithm of the interval length. -/
namespace Erdos142Work
local notation "r₅" => Set.IsAPOfLengthFree.maxCard 5

/-- The largest t with t³ ≤ L. -/
def cubeRootFloor (L : ℕ) : ℕ := Nat.findGreatest (fun j => j^3 ≤ L) L

private theorem cubeRoot_bounds {L : ℕ} (hL : 1 ≤ L) :
    0 < cubeRootFloor L ∧ (cubeRootFloor L)^3 ≤ L ∧ L < (cubeRootFloor L+1)^3 := by
  have hone : (1:ℕ)^3 ≤ L := by simpa
  let P := fun j : ℕ => j^3 ≤ L
  have ht : 1 ≤ cubeRootFloor L := Nat.le_findGreatest (P := P) hL hone
  have hcube : (cubeRootFloor L)^3 ≤ L := Nat.findGreatest_spec (P := P) hL hone
  refine ⟨ht, hcube, ?_⟩
  by_contra! h
  have hx : cubeRootFloor L + 1 ≤ L := by
    have hpow : cubeRootFloor L+1 ≤ (cubeRootFloor L+1)^3 := Nat.le_self_pow (by decide) _
    omega
  have hh := Nat.le_findGreatest (P := P) hx h
  change cubeRootFloor L+1 ≤ cubeRootFloor L at hh
  omega

/-- For every N ≥ 2, the largest five-term-progression-free subset of [1,N]
has size at least N / 2^(26 floor((log₂ N)^(1/3))). -/
theorem rankin_five_all (N : ℕ) (hN : 2 ≤ N) :
    N ≤ 2^(26*cubeRootFloor (Nat.log 2 N)) * r₅ N := by
  let L := Nat.log 2 N
  let t := cubeRootFloor L
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  obtain ⟨ht,hlo,hhi⟩ := cubeRoot_bounds hL
  change 0 < t at ht
  change t^3 ≤ L at hlo
  change L < (t+1)^3 at hhi
  have htL : t ≤ L := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hlo
  let u := L / t - 1
  have hdiv : 1 ≤ L/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa using htL)
  have hq : u+1 = L/t := by dsimp [u]; omega
  have hfloor : (u+1)*t ≤ L := hq ▸ Nat.div_mul_le_self _ _
  have hrem : L < (u+1)*t+t := by
    have h := Nat.mod_add_div L t
    have hlt := Nat.mod_lt L ht
    rw [← hq, mul_comm t] at h
    omega
  have hu : u ≤ t^2+6*t := by
    by_contra! hu
    have h := Nat.mul_le_mul_right t (show t^2+6*t+2 ≤ u+1 by omega)
    have h2 : t ≤ t^2 := by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) t
    nlinarith only [h, hfloor, hhi, ht, h2]
  have hb := rankin_power_box t u ht hu
  have upper : 2^((u+1)*t) ≤ N :=
    (Nat.pow_le_pow_right (by decide) hfloor).trans (Nat.pow_log_le_self _ (by omega : N ≠ 0))
  have hs := maxCard_mono_interval (by decide : 2 ≤ 5) upper
  have hc := hb.trans (Nat.mul_le_mul_left _ hs)
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  change N < 2^(L+1) at hn
  have hexp : L+1 ≤ u*t+2*t := by rw [add_mul, one_mul] at hrem; omega
  calc
    N ≤ 2^(u*t+2*t) := hn.le.trans (Nat.pow_le_pow_right (by decide) hexp)
    _ = 2^(2*t)*2^(u*t) := by rw [pow_add, mul_comm]
    _ ≤ 2^(2*t)*(2^(24*t)*r₅ N) := Nat.mul_le_mul_left _ hc
    _ = 2^(26*t)*r₅ N := by rw [← mul_assoc, ← pow_add]; congr 2; omega


/-- The classical five-term Rankin rate in natural logarithms, with an explicit
constant. A k-term progression with k ≥ 5 contains a five-term one. -/
theorem rankin_lower_bound {k N : ℕ} (hk : 5 ≤ k) (hN : 2 ≤ N) :
    (N : ℝ) * Real.exp (-26 * (Real.log N) ^ ((3 : ℝ)⁻¹)) ≤
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) := by
  let t := cubeRootFloor (Nat.log 2 N)
  have hL : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hc := (cubeRoot_bounds hL).2.1
  have hp : (2 : ℕ)^(t^3) ≤ N :=
    (Nat.pow_le_pow_right (by decide) hc).trans (Nat.pow_log_le_self _ (by omega : N ≠ 0))
  have hr : (2 : ℝ)^(t^3) ≤ N := by exact_mod_cast hp
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  push_cast at hl
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have lpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have lone : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have cube : Real.log 2 ^ 3 ≤ Real.log 2 := by
    calc (Real.log 2)^3 = (Real.log 2) * (Real.log 2) * (Real.log 2) := by ring
         _ ≤ 1 * 1 * Real.log 2 := by gcongr
         _ = _ := by ring
  have hroot : (t:ℝ)*Real.log 2 ≤ (Real.log N)^((3:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (Real.log_nonneg hNreal) (by norm_num)).mpr
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    exact (mul_le_mul_of_nonneg_left cube (by positivity)).trans hl
  have hexp : ((2:ℝ)^(26*t)) ≤ Real.exp (26*(Real.log N)^((3:ℝ)⁻¹)) := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  obtain ⟨A, hsub, hf, hcard⟩ := exists_maxCard_range (by decide : 2 ≤ 5) N
  have hf' : Free k A := fun f d hm hd =>
    hf f d (fun i hi => hm i (by omega)) (fun i hi => hd i (by omega))
  have hmono : r₅ N ≤ Set.IsAPOfLengthFree.maxCard k N := by
    rw [← hcard]
    exact card_le_maxCard_range (by omega) hsub hf'
  have hnat := (rankin_five_all N hN).trans (Nat.mul_le_mul_left _ hmono)
  have hreal : (N:ℝ) ≤ (2:ℝ)^(26*t) * (Set.IsAPOfLengthFree.maxCard k N : ℝ) := by exact_mod_cast hnat
  have hbig := hreal.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
  rw [show -26*(Real.log N)^((3:ℝ)⁻¹) = -(26*(Real.log N)^((3:ℝ)⁻¹)) by ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm] using hbig

end Erdos142Work
