import Erdos142Work.Bounds
import Erdos142Work.UpperTransfer
import Erdos142Work.RankinRecurrence

namespace Erdos142Work

open Finset
local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Using every residue but one in prime radix `p` multiplies an extremal set
by `p-1` inside an interval `p` times as long. -/
theorem prime_scale_lower {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) (N : ℕ) :
    (p-1) * r k N ≤ r k (p*N) := by
  have hk := hp.two_le.trans hpk
  cases N with
  | zero =>
    have hz : r k 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using maxCard_mul_scale k 0 1 hk)
    simp [hz]
  | succ n =>
    have sub : range (p-1) ⊆ range p := range_mono (Nat.sub_le _ _)
    have hlt : p-1 < p := by have := hp.pos; omega
    have hcy := cyclicFree_prime hp hpk hlt (show p-1 ∉ range (p-1) by simp)
    have h := cyclic_step hp.pos hk sub Subset.rfl hcy (n+1)
    simp only [card_range, Nat.add_sub_cancel] at h
    exact h.trans (maxCard_mono_interval hk (by rw [Nat.mul_succ]; omega))

/-- Compare a prime digit product with a partition into intervals of size
`2*N` and one remaining interval of size `N`. -/
theorem prime_doubling_lower {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hpk : p ≤ k) (N : ℕ) :
    (p-2) * r k N ≤ (p/2) * r k (2*N) := by
  have hk := hp.two_le.trans hpk
  obtain ⟨j, hj⟩ := hodd
  have split : p = p/2*2+1 := by omega
  have width : p*N = p/2*(2*N)+N := calc
    p*N = (p/2*2+1)*N := congrArg (· * N) split
    _ = _ := by ring
  have h := prime_scale_lower hp hpk N
  rw [width] at h
  have hh := h.trans ((maxCard_subadd k _ _ hk).trans
    (Nat.add_le_add_right (maxCard_mul_scale k (p/2) (2*N) hk) _))
  have he : (p-2+1) = p-1 := by have := hp.two_le; omega
  rw [← he, Nat.succ_mul] at hh
  exact Nat.le_of_add_le_add_right hh

/-- A longest progression-free subset of the doubled interval gains at
least half the original extremal size whenever the forbidden length is at least five. -/
theorem three_mul_le_two_mul_doubling {k : ℕ} (hk : 5 ≤ k) (N : ℕ) :
    3 * r k N ≤ 2 * r k (2*N) :=
  prime_doubling_lower (p := 5) (by decide) (by decide) hk N

end Erdos142Work
