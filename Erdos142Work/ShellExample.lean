import Erdos142Work.ShellBand

/-! A concrete five-term example obtained from six squared-norm levels. -/
namespace Erdos142Work
open Finset

def sixLevels : Finset ℕ := {0, 2, 4, 7, 9, 11}

private theorem sixLevels_check :
    ∀ a ∈ sixLevels, ∀ b ∈ sixLevels, ∀ c ∈ sixLevels,
    ∀ u ∈ sixLevels, ∀ v ∈ sixLevels,
    (a+c+c+c = u+b+b+b ∧ b+u+u+u = v+c+c+c) →
    a = b ∧ b = c ∧ c = u ∧ u = v := by
  decide

theorem quadFree5_sixLevels : QuadFree5 (sixLevels : Set ℕ) := by
  intro a b c u v ha hb hc hu hv h
  exact sixLevels_check a ha b hb c hc u hu v hv h

/-- Squared norms 10, 12, 14, 17, 19 and 21 together select 31 points. -/
theorem sixLevelShell_card :
    (translatedShell (Behrend.box 3 5) (fun x => ∑ i, x i ^ 2) sixLevels 0 10).card = 31 := by
  decide

/-- The six-level shell encodes a five-term-progression-free set in [1,365]. -/
theorem sixLevelShell_le_r5 : 31 ≤ Set.IsAPOfLengthFree.maxCard 5 365 := by
  have h := card_translated_spheres_le (n := 3) (m := 5) (R := 0) (s := 10) quadFree5_sixLevels
  rwa [sixLevelShell_card, show shellWidth 3 5 = 365 by decide] at h

private theorem sixLevels_le_eleven : ∀ a ∈ sixLevels, a ≤ 11 := by decide

/-- Across the entire four-dimensional digit box, 625 points and 76 possible shifts
give a lower bound of 50. -/
theorem sixLevelBox_le_r5 : 50 ≤ Set.IsAPOfLengthFree.maxCard 5 3281 := by
  have h := rankin_shell_bound 4 5 11 quadFree5_sixLevels sixLevels_le_eleven
  rw [show sixLevels.card = 6 by decide, show shellWidth 4 5 = 3281 by decide] at h
  omega

/-- Exactly 478 of the 625 points have squared norm between 9 and 36. -/
theorem sixLevelBand_card : (shellBand 4 5 9 36).card = 478 := by
  set_option maxRecDepth 4096 in decide

/-- Averaging over the 39 shifts that meet the band improves the lower bound to 74. -/
theorem sixLevelBand_le_r5 : 74 ≤ Set.IsAPOfLengthFree.maxCard 5 3281 := by
  have h := rankin_shell_band_bound 4 5 9 36 11 quadFree5_sixLevels sixLevels_le_eleven
  rw [sixLevelBand_card, show sixLevels.card = 6 by decide,
    show shellWidth 4 5 = 3281 by decide] at h
  omega

end Erdos142Work
