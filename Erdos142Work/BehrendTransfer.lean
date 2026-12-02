import Erdos142Work.Extremal
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The three-term Roth number in mathlib agrees with the extremal number in Erdős 142. -/
namespace Erdos142Work

/-- The first three terms of any signed progression form a midpoint triple. -/
private theorem free_of_threeAPFree {k : ℕ} (hk : 3 ≤ k) {A : Finset ℕ}
    (hA : ThreeAPFree (A : Set ℕ)) : Free k A := by
  intro f d hm hd
  have h₀ : (f 1 : ℤ) - f 0 = d := hd 0 (by omega)
  have h₁ : (f 2 : ℤ) - f 1 = d := hd 1 (by omega)
  have he := hA (hm 0 (by omega)) (hm 1 (by omega)) (hm 2 (by omega))
    (show f 0 + f 2 = f 1 + f 1 by omega)
  omega

/-- Any translated three-term extremizer supplies a k-term-free witness for k ≥ 3. -/
theorem rothNumberNat_le_maxCard {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    rothNumberNat N ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A, hA, hc, haf⟩ := rothNumberNat_spec N
  rw [← hc]
  exact card_le_maxCard_range (by omega) hA (free_of_threeAPFree hk haf)

/-- The zero-based Roth number and the one-based Erdős extremal number agree. -/
theorem maxCard_three_eq_rothNumberNat (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard 3 N = rothNumberNat N := by
  apply Nat.le_antisymm _ (rothNumberNat_le_maxCard (by decide : 3 ≤ 3) N)
  obtain ⟨A, hA, hf, hc⟩ := exists_maxCard_range (by decide : 2 ≤ 3) N
  apply ThreeAPFree.le_rothNumberNat A _ (fun x hx => Finset.mem_range.mp (hA hx)) hc
  intro a ha b hb c hc' hm
  let f (i : ℕ) := if i = 0 then a else if i = 1 then b else c
  have he : (b : ℤ) - a = 0 := hf f _ (by
    intro i hi
    interval_cases i <;> simp_all [f]) (by
    intro i hi
    have : i < 2 := by omega
    interval_cases i
    · simp [f]
    · simp [f]
      omega)
  omega

/-- Behrend's explicit lower bound in the official Erdős 142 notation, valid for all N. -/
theorem behrend_lower_bound {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) :=
  Behrend.roth_lower_bound.trans (by exact_mod_cast rothNumberNat_le_maxCard hk N)

end Erdos142Work
