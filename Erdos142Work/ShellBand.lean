import Erdos142Work.RankinShell

namespace Erdos142Work

open Finset

/-- Digit vectors whose squared Euclidean norm lies between `L` and `U`, inclusive. -/
def shellBand (n m L U : ℕ) : Finset (Fin n → ℕ) :=
  (Behrend.box n m).filter fun x => L ≤ ∑ i, x i ^ 2 ∧ ∑ i, x i ^ 2 ≤ U

/-- Averaging translates over a band costs its width plus the diameter of the seed. -/
theorem rankin_shell_band_bound (n m L U R : ℕ) {A : Finset ℕ}
    (hA : QuadFree5 (A : Set ℕ)) (hR : ∀ a ∈ A, a ≤ R) :
    (shellBand n m L U).card * A.card ≤
      (U - L + R + 1) * Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m) := by
  let q (x : Fin n → ℕ) := ∑ i, x i ^ 2
  have levels (x : Fin n → ℕ) (hx : x ∈ shellBand n m L U) : L ≤ q x ∧ q x ≤ U :=
    (mem_filter.mp hx).2
  obtain ⟨s, _, hs⟩ := exists_large_translatedShell (shellBand n m L U)
    (fun x => q x - L) A (Q := U - L) (fun x hx => Nat.sub_le_sub_right (levels x hx).2 L) hR
  have hsub : translatedShell (shellBand n m L U) (fun x => q x - L) A R s ⊆
      translatedShell (Behrend.box n m) q A R (s + L) := by
    intro x hx
    obtain ⟨hx, a, ha, h⟩ := mem_filter.mp hx
    change s + a = q x - L + R at h
    have hL := (levels x hx).1
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, a, ha, by omega⟩
  exact hs.trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_translated_spheres_le hA)))

end Erdos142Work
