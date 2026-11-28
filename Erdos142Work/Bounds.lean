import Erdos142Work.Extremal
import Erdos142Work.PrimeDigits

/-! Iterated modular digit bounds for the one-based extremal function in Erdős problem 142. -/
namespace Erdos142Work
open Finset
local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Width of the interval containing t digits in radix b, with allowed digits
between 0 and w−1. -/
def digitWidth (b w : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => b * (digitWidth b w t - 1) + w

/-- A certified low alphabet multiplies any extremal high-digit set. -/
theorem cyclic_step {b k w : ℕ} (hb : 0 < b) (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ range b) (hw : A ⊆ range w) (hcy : CyclicFree b k A) (n : ℕ) :
    A.card * r k n ≤ r k (b*(n-1)+w) := by
  obtain ⟨C, hC, hfree, hcard⟩ := exists_maxCard_range hk n
  have hf := free_cyclic_blocks hb hk hA hcy hfree
  have bound := card_le_maxCard_range hk (blocks_subset hw hC) hf
  rwa [card_blocks_of_digits hb hA, hcard] at bound

/-- Repeating the same alphabet t times gives an all-scales lower bound. -/
theorem cyclic_powers {b k w : ℕ} (hb : 0 < b) (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ range b) (hw : A ⊆ range w) (hcy : CyclicFree b k A) (t : ℕ) :
    A.card ^ t ≤ r k (digitWidth b w t) := by
  induction t with
  | zero =>
    have hf : Free k ({0} : Finset ℕ) := by
      intro f d hm hd
      have h0 : f 0 = 0 := mem_singleton.mp (hm 0 (by omega))
      have h1 : f 1 = 0 := mem_singleton.mp (hm 1 (by omega))
      have h := hd 0 (by omega)
      simpa [h0,h1] using h.symm
    have hs : ({0} : Finset ℕ) ⊆ range 1 := by simp
    simpa [digitWidth] using card_le_maxCard_range hk hs hf
  | succ t ih =>
    rw [pow_succ', digitWidth]
    exact (Nat.mul_le_mul_left _ ih).trans (cyclic_step hb hk hA hw hcy _)

/-- Omitting the last digit in a prime radix gives a construction for k ≥ p. -/
theorem prime_powers {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) (t : ℕ) :
    (p-1)^t ≤ r k (digitWidth p (p-1) t) := by
  have hA : range (p-1) ⊆ range p := range_mono (Nat.sub_le _ _)
  have hlow : p-1 < p := by have := hp.pos; omega
  have hcy : CyclicFree p k (range (p-1)) := cyclicFree_prime hp hpk hlow (by simp)
  simpa using cyclic_powers hp.pos (hp.two_le.trans hpk) hA Subset.rfl hcy t

/-- Sixty-four integers in [1,94] avoid every nonconstant five-term progression. -/
theorem sixty_four_le_r5 : 64 ≤ r 5 94 :=
  prime_powers (p := 5) (k := 5) (by decide) le_rfl 3

/-- Six residues supporting no nonconstant four-term progression modulo eleven. -/
def fourDigits : Finset ℕ := {0, 1, 2, 4, 5, 7}

theorem fourDigits_cyclic : CyclicFree 11 4 fourDigits := by
  unfold CyclicFree
  decide

/-- The six-digit base-11 construction works in every dimension. -/
theorem four_powers (t : ℕ) : 6^t ≤ r 4 (digitWidth 11 8 t) := by
  have hA : fourDigits ⊆ range 11 := by decide
  have hw : fourDigits ⊆ range 8 := by decide
  have hc : fourDigits.card = 6 := by decide
  simpa only [hc] using cyclic_powers (by decide : 0 < 11) (by decide : 2 ≤ 4) hA hw fourDigits_cyclic t

/-- A concrete three-digit instance in the official one-based interval. -/
theorem two_hundred_sixteen_le_r4 : 216 ≤ r 4 932 := four_powers 3

end Erdos142Work
