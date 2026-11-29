import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Averaging over all translates of a specified set of integer norm levels. -/
namespace Erdos142Work

open Finset

/-- The points whose level belongs to the integer translate A + (s − R).
Writing the condition as an equality in ℕ supports negative shifts. -/
def translatedShell {α : Type*} (X : Finset α) (q : α → ℕ) (A : Finset ℕ) (R s : ℕ) :
    Finset α :=
  X.filter fun x => ∃ a ∈ A, s + a = q x + R

/-- Given points at levels 0 through Q and allowed levels in 0 through R,
one of the Q + R + 1 translates captures at least its average number of points. -/
theorem exists_large_translatedShell {α : Type*} (X : Finset α) (q : α → ℕ)
    (A : Finset ℕ) {Q R : ℕ} (hq : ∀ x ∈ X, q x ≤ Q) (hA : ∀ a ∈ A, a ≤ R) :
    ∃ s ≤ Q + R, X.card * A.card ≤ (Q + R + 1) * (translatedShell X q A R s).card := by
  classical
  let shifts := range (Q + R + 1)
  let hit (x : α) (s : ℕ) : Prop := ∃ a ∈ A, s + a = q x + R
  have hnon : shifts.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨s, hs, hmax⟩ := shifts.exists_max_image (fun t => (X.bipartiteBelow hit t).card) hnon
  have above (x : α) (hx : x ∈ X) : A.card ≤ (shifts.bipartiteAbove hit x).card := by
    let shift (a : ℕ) := q x + R - a
    have hInj : Set.InjOn shift A := by
      intro a ha b hb h
      dsimp [shift] at h
      have := hA a ha
      have := hA b hb
      omega
    rw [← card_image_of_injOn hInj]
    apply card_le_card
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have := hA a ha
    have := hq x hx
    exact (mem_bipartiteAbove hit).mpr ⟨mem_range.mpr (by dsimp [shift]; omega),
      a, ha, by dsimp [shift]; omega⟩
  have h := card_mul_le_card_mul hit above hmax
  refine ⟨s, Nat.le_of_lt_succ (mem_range.mp hs), ?_⟩
  simpa [shifts, translatedShell, bipartiteBelow, hit] using h

/-- Squared Euclidean norm of a digit vector. -/
def digitBoxRadiusSq {d m : ℕ} (v : Fin d → Fin m) : ℕ :=
  ∑ i, (v i).val ^ 2

theorem digitBoxRadiusSq_le {d m : ℕ} (v : Fin d → Fin m) :
    digitBoxRadiusSq v ≤ d * (m-1)^2 := by
  unfold digitBoxRadiusSq
  calc
    ∑ i, (v i).val ^ 2 ≤ ∑ _i : Fin d, (m-1)^2 := by
      apply sum_le_sum
      intro i _
      exact Nat.pow_le_pow_left (by have := (v i).isLt; omega) 2
    _ = _ := by simp

/-- At least the average number of the m^d digit vectors land on a translate
of the chosen set of squared norms. This includes the case of a single sphere. -/
theorem exists_large_digitBoxShell (d m : ℕ) (A : Finset ℕ) {R : ℕ}
    (hA : ∀ a ∈ A, a ≤ R) :
    ∃ s ≤ d * (m-1)^2 + R,
      m^d * A.card ≤ (d * (m-1)^2 + R + 1) *
        (translatedShell univ (@digitBoxRadiusSq d m) A R s).card := by
  simpa using exists_large_translatedShell univ (@digitBoxRadiusSq d m) A
    (fun x _ => digitBoxRadiusSq_le x) hA

end Erdos142Work
