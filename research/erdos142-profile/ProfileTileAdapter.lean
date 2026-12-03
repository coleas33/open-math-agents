import ProfileBlock
import RefinedTileHeight

/-!
Adapts caprest's signed-coordinate profile seed (commit 362d5d3) to
ReSparkOS's modular-row and squared-chord interface (commit ba7f968).
The second representative is translated by one half before taking heights.
-/
namespace ProfileTileAdapter
open Erdos142Profile RefinedRowGeometry Set MeasureTheory
noncomputable section

def signed (p : Pt) : ℝ × ℝ := (p.1, p.2-1/2)

def tile (δ : ℝ) (p : Pt) : Prop := signed p ∈ seed δ

def height (K : ℝ) (p : Pt) : ℝ := potential K (signed p)

theorem measurable_signed : Measurable signed := by unfold signed; fun_prop

theorem tile_measurable (δ : ℝ) : MeasurableSet {p | tile δ p} :=
  (measurable_seed δ).preimage measurable_signed

theorem height_measurable (K : ℝ) : Measurable (height K) :=
  (measurable_potential K).comp measurable_signed

private theorem signed_bounds {δ : ℝ} (hd : 0 < δ) (p : Point) (hp : InBlock δ p) :
    0 < p.t ∧ p.t < 1 ∧ -(1/2 : ℝ) < u p ∧ u p < 1/2 := by
  rcases p with ⟨t,s,v⟩
  cases s with
  | low =>
    change 0 < t ∧ t < 1/2 ∧ 2*|v| < lowWidth t at hp
    have h := hp.2.2.trans_le (min_le_left _ _)
    simp only [u, tag, Int.cast_zero, zero_div, zero_add]
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  | minus =>
    change 1/2+δ < t ∧ t < 5/6 ∧ 4*|v| < highWidth (t-1/2) at hp
    have h := hp.2.2.trans_le (min_le_left _ _)
    norm_num [u, tag]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1],
      by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  | plus =>
    change 1/2+δ < t ∧ t < 5/6 ∧ 4*|v| < highWidth (t-1/2) at hp
    have h := hp.2.2.trans_le (min_le_left _ _)
    norm_num [u, tag]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1],
      by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩

theorem tile_subset_fundamental {δ : ℝ} (hd : 0 < δ) :
    {p : Pt | tile δ p} ⊆ Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
  intro p hp
  obtain ⟨q, hq, ht, hu⟩ := mem_seed_iff.mp hp
  change q.t = p.1 at ht
  change u q = p.2-1/2 at hu
  obtain ⟨lo, hi, left, right⟩ := signed_bounds hd q hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem height_bounds {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) (p : Pt) (hp : tile δ p) :
    0 ≤ height K p ∧ height K p ≤ 3*K :=
  seed_potential_bounds hd hK hp

theorem gain {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) (hs : 8 ≤ K*δ^2)
    (x y z : Pt) (hx : tile δ x) (hy : tile δ y) (hz : tile δ z) (row : ModRow x y z) :
    RefinedTileHeight.chord x z ≤ height K x + height K z - 2*height K y := by
  obtain ⟨a, b, ha, hb⟩ := row
  have v : ∃ j : ℤ, 2*(signed y).1 = (signed x).1 + (signed z).1 + j := by
    refine ⟨-a, ?_⟩
    simp only [signed, Int.cast_neg]
    linarith
  have u' : ∃ j : ℤ, 2*(signed y).2 = (signed x).2 + (signed z).2 + j := by
    refine ⟨-b, ?_⟩
    simp only [signed, Int.cast_neg]
    linarith
  have major := seed_midpoint hd hK hs hx hy hz v u'
  apply le_trans _ major
  unfold RefinedTileHeight.chord signed
  dsimp
  nlinarith only [mul_nonneg (show 0 ≤ K by linarith) (sq_nonneg (x.1-z.1))]

theorem admissible {δ K : ℝ} (hd : 0 < δ) (hK : 8 ≤ K) (hs : 8 ≤ K*δ^2) :
    MeasurableSet {p | tile δ p} ∧ Measurable (height K) ∧
    (∀ p, tile δ p → 0 ≤ height K p ∧ height K p ≤ 3*K) ∧
    (∀ x y z, tile δ x → tile δ y → tile δ z → ModRow x y z →
      RefinedTileHeight.chord x z ≤ height K x + height K z - 2*height K y) :=
  ⟨tile_measurable δ, height_measurable K, height_bounds hd hK, gain hd hK hs⟩

end
end ProfileTileAdapter
