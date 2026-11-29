import Erdos142Work.Concentration
import Erdos142Work.RankinRecurrence

/-! Concentration in either digit box of the five-term Rankin construction. -/
namespace Erdos142Work

open Finset

/-- A single sphere satisfies the better of the full-range and central-band estimates. -/
theorem exists_concentrated_lattice_sphere (d m H : ℕ) (hm : 0 < m) (hH : 0 < H)
    (hw : 2*d*(m-1)^4 ≤ H^2) :
    ∃ r, m^d ≤ min (d*(m-1)^2+1) (2*(2*H+1)) * (Behrend.sphere d m r).card := by
  by_cases h : d*(m-1)^2+1 ≤ 2*(2*H+1)
  · simpa only [min_eq_left h] using exists_large_lattice_sphere d m
  rw [min_eq_right (le_of_not_ge h)]
  obtain ⟨L,hL⟩ := exists_half_shellBand d m H hm hH hw
  let band := shellBand d m L (L+2*H)
  let q (x : Fin d → ℕ) := ∑ i, x i ^ 2
  have levels {x} (hx : x ∈ band) : L ≤ q x ∧ q x ≤ L+2*H := (mem_filter.mp hx).2
  obtain ⟨s,_,hs⟩ := exists_large_translatedShell band (fun x => q x - L) {0}
    (Q := 2*H) (R := 0) (fun _ hx => by have := (levels hx).2; omega) (by simp)
  have hsub : translatedShell band (fun x => q x - L) {0} 0 s ⊆ Behrend.sphere d m (L+s) := by
    intro x hx
    have hx₁ := (mem_filter.mp hx).1
    have hx₂ : s = q x - L := by simpa using (mem_filter.mp hx).2
    have hlow := (levels hx₁).1
    exact mem_filter.mpr ⟨(mem_filter.mp hx₁).1, show q x = L+s by omega⟩
  simp only [card_singleton, mul_one, Nat.add_zero] at hs
  refine ⟨L+s, ?_⟩
  calc
    m^d ≤ 2 * band.card := hL
    _ ≤ 2 * ((2*H+1) * (Behrend.sphere d m (L+s)).card) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
    _ = _ := (mul_assoc _ _ _).symm

/-- The greatest integer encoded by e digits from 0 through p−1 in radix 4p−3. -/
def seedRadiusBound (e p : ℕ) := ∑ i : Fin e, (p-1)*(4*p-3)^(i:ℕ)

/-- The inner sphere and the outer union of shells may independently use
the full norm range or the shorter band guaranteed by the second moment. -/
theorem rankin_concentrated_two_stage (n m e p H K : ℕ)
    (hm : 0 < m) (hp : 0 < p) (hH : 0 < H) (hK : 0 < K)
    (hinner : 2*e*(p-1)^4 ≤ H^2) (houter : 2*n*(m-1)^4 ≤ K^2) :
    m^n * p^e ≤ min (e*(p-1)^2+1) (2*(2*H+1)) *
      min (n*(m-1)^2 + seedRadiusBound e p + 1) (2*(2*K + seedRadiusBound e p + 1)) *
      Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m) := by
  obtain ⟨r,hr⟩ := exists_concentrated_lattice_sphere e p H hp hH hinner
  let A := quadraticSeed e p r
  let R := seedRadiusBound e p
  have ha := quadFree5_quadraticSeed e p r hp
  have hR : ∀ a ∈ A, a ≤ R := by
    rintro _ ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact Behrend.map_monotone (4*p-3) fun i =>
      Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i)
  have inner : p^e ≤ min (e*(p-1)^2+1) (2*(2*H+1))*A.card := by
    simpa only [A, card_quadraticSeed e p r hp] using hr
  have outer : m^n * A.card ≤ min (n*(m-1)^2+R+1) (2*(2*K+R+1)) *
      Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m) := by
    rw [← Nat.mul_min_mul_right, le_min_iff]
    exact ⟨rankin_shell_bound n m R ha hR, rankin_concentrated_shell n m K R hm hK houter ha hR⟩
  calc
    _ ≤ m^n * (min (e*(p-1)^2+1) (2*(2*H+1))*A.card) := Nat.mul_le_mul_left _ inner
    _ = min (e*(p-1)^2+1) (2*(2*H+1)) * (m^n*A.card) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ outer

end Erdos142Work
