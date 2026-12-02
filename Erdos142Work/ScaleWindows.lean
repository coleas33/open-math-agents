import Erdos142Work.ScaleLoss
import Erdos142Work.ScaleInterpolation

/-! Quantitative control of whole blocks of scales rather than isolated dilations. -/
namespace Erdos142Work
open Finset

/-- Log density lost from b^j to b^(j+h). -/
noncomputable def windowLoss (k b j h : ℕ) : ℝ :=
  ∑ i ∈ range h, scaleLoss k b (j+i)

theorem windowLoss_eq (k b j h : ℕ) :
    windowLoss k b j h = (h:ℝ)*Real.log b + Real.log (Set.IsAPOfLengthFree.maxCard k (b^j))
      - Real.log (Set.IsAPOfLengthFree.maxCard k (b^(j+h))) := by
  unfold windowLoss
  induction h with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,scaleLoss]
    rw [show j + (n + 1) = j + n + 1 by omega]
    push_cast
    ring

private theorem sum_windowLoss_le {k b : ℕ} (hk : 2 ≤ k) (hb : 1 < b) (J h : ℕ) :
    ∑ j ∈ range J, windowLoss k b j h ≤ (h:ℝ) * ∑ j ∈ range (J+h), scaleLoss k b j := by
  let f := scaleLoss k b
  have hnon (j : ℕ) : 0 ≤ f j := scaleLoss_nonneg hk hb j
  have segment (i : ℕ) (hi : i ∈ range h) :
      ∑ j ∈ range J, f (j+i) ≤ ∑ j ∈ range (J+h), f j := by
    have h₁ : (∑ j ∈ range i, f j) ≥ 0 := sum_nonneg fun j _ => hnon j
    have h₂ : (∑ j ∈ range (i+J), f j) ≤ ∑ j ∈ range (J+h), f j := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by have := mem_range.mp hi; omega))
      exact fun j _ _ => hnon j
    rw [sum_range_add] at h₂
    simpa only [Nat.add_comm i] using (le_add_of_nonneg_left h₁).trans h₂
  unfold windowLoss
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range h, ∑ j ∈ range (J+h), f j := sum_le_sum segment
    _ = _ := by simp [f]

/-- A bound on total loss supplies the same exceptional-scale estimate for a
window of h successive dilations, with a factor of h for the overlaps. -/
theorem exceptionalWindows_bound {k b : ℕ} (hk : 5 ≤ k) (hb : 1 < b) (J h : ℕ) (ε : ℝ) :
    (((range J).filter (fun j => ε ≤ windowLoss k b j h)).card : ℝ)*ε ≤
      h * ((19/2:ℝ)*(((J+h:ℕ):ℝ)*Real.log b)^((3:ℝ)⁻¹)) := by
  let bad := (range J).filter (fun j => ε ≤ windowLoss k b j h)
  have hn (j : ℕ) : 0 ≤ windowLoss k b j h := sum_nonneg fun i _ => scaleLoss_nonneg (by omega) hb _
  calc
    _ = ∑ _j ∈ bad, ε := by simp [bad]
    _ ≤ ∑ j ∈ bad, windowLoss k b j h := sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hn j)).trans
      ((sum_windowLoss_le (by omega) hb J h).trans
        (mul_le_mul_of_nonneg_left (sum_scaleLoss_rankin hk hb (J+h)) (by positivity)))

end Erdos142Work
