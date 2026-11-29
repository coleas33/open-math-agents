import Erdos142Work.RankinShell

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

end Erdos142Work
