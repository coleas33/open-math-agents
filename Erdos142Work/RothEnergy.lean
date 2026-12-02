import Erdos142Work.BehrendTransfer
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.Additive.Energy

/-! Quantitative upper-side constraints for the three-term extremal number. -/
namespace Erdos142Work

open Finset
open scoped Pointwise Combinatorics.Additive

/-- The explicit tower-type threshold in the regularity proof of Roth's theorem,
transferred to the interval convention of Erdős 142. -/
theorem maxCard_three_lt_of_cornersBound {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN : cornersTheoremBound (ε/3) ≤ N) :
    (Set.IsAPOfLengthFree.maxCard 3 N : ℝ) < ε*N := by
  rw [maxCard_three_eq_rothNumberNat]
  obtain ⟨A,hA,hc,hf⟩ := rothNumberNat_spec N
  rw [← hc]
  exact lt_of_not_ge fun h => roth_3ap_theorem_nat ε hε hN A hA h hf

/-- In a three-term-progression-free set, all doubled elements have exactly one
ordered sum representation. Cauchy–Schwarz on the other sums yields an excess
of additive energy over the unrestricted lower bound. -/
theorem threeAPFree_off_diagonal_energy (A : Finset ℕ) (hf : ThreeAPFree (A : Set ℕ)) :
    (A.card^2-A.card)^2 ≤ ((A+A).card-A.card) * (A.addEnergy A-A.card) := by
  let T := A+A
  let D := A.image fun a => a+a
  let f (t : ℕ) := ((A ×ˢ A).filter fun xy => xy.1+xy.2=t).card
  have sub : D ⊆ T := by
    rintro _ ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact add_mem_add ha ha
  have dc : D.card = A.card := card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have one : ∀ t ∈ D, f t = 1 := by
    rintro _ ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    apply card_eq_one.mpr
    refine ⟨(a,a),?_⟩
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hs⟩
      have := hf hx ha hy hs
      exact ⟨this,by omega⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨ha,ha⟩,rfl⟩
  have split (w : ℕ → ℕ) (hw : ∀ t ∈ D, w t = 1) :
      (∑ t ∈ T \ D, w t) + A.card = ∑ t ∈ T, w t := by
    have dsum : (∑ t ∈ D, w t) = A.card := by
      calc
        _ = ∑ _t ∈ D, 1 := sum_congr rfl hw
        _ = _ := by simp [dc]
    rw [← dsum, sum_sdiff sub]
  have mass : ∑ t ∈ T, f t = A.card^2 := by
    dsimp only [f]
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    · simp [pow_two]
    · rintro ⟨a,b⟩ hab
      exact add_mem_add (mem_product.mp hab).1 (mem_product.mp hab).2
  have energy : ∑ t ∈ T, (f t)^2 = A.addEnergy A := (addEnergy_eq_sum_sq' A A).symm
  have h₁ := split f one
  have h₂ := split (fun t => (f t)^2) (fun t ht => by rw [one t ht]; decide)
  rw [mass] at h₁
  rw [energy] at h₂
  have cs : (∑ t ∈ T \ D, f t)^2 ≤ (T \ D).card * ∑ t ∈ T \ D, (f t)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (T \ D) 1 f
  rw [card_sdiff_of_subset sub, dc] at cs
  rw [← h₁, ← h₂]
  simpa [T] using cs

end Erdos142Work
