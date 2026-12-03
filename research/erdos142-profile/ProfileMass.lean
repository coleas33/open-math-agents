import ProfileTileAdapter
import TileHaarMass

/-! The area of the profile seed transfers without loss to every product torus. -/
namespace ProfileMass

open Set MeasureTheory Erdos142Profile ProfileTileAdapter IntegerHeightSlice

/-- Translation to the unit square preserves the planar seed's Lebesgue area. -/
theorem translated_volume (δ : ℝ) : volume {p | tile δ p} = volume (seed δ) := by
  change volume (Prod.map id (fun y : ℝ => y-1/2) ⁻¹' seed δ) = _
  have h₁ := MeasurePreserving.id (volume : Measure ℝ)
  have h₂ := measurePreserving_sub_right (volume : Measure ℝ) (1/2 : ℝ)
  exact (h₁.prod h₂).measure_preimage
    (measurable_seed δ).nullMeasurableSet

/-- The probability that every planar coordinate lies in the translated seed. -/
theorem tile_mass_lower (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1/3) :
    (71/240-δ/2)^d ≤ volume.real {x : Torus d | ∀ i, tile δ (actual x i)} := by
  rw [TileHaarMass.tile_mass d (tile_measurable δ) (tile_subset_fundamental hδ),
    measureReal_def, translated_volume]
  have hpos : 0 ≤ 71/240 - δ/2 := by linarith
  apply pow_le_pow_left₀ hpos
  have hfin : volume (seed δ) ≠ ⊤ := by
    rw [seed_volume hδ.le h₁]
    exact ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hpos] using
    ENNReal.toReal_mono hfin (seed_volume_lower hδ.le h₁)

end ProfileMass
