import Erdos142Work.RankinShell
import Erdos142Work.QuadraticSeed

/-! A finite two-stage Rankin inequality. The first digit box supplies the allowed
squared radii for the second, and averaging supplies both cardinality factors. -/
namespace Erdos142Work
open Finset

theorem maxCard_mono_interval {k : ℕ} (hk : 2 ≤ k) {M N : ℕ} (h : M ≤ N) :
    Set.IsAPOfLengthFree.maxCard k M ≤ Set.IsAPOfLengthFree.maxCard k N := by
  obtain ⟨A, ha, hf, hc⟩ := exists_maxCard_range hk M
  rw [← hc]
  exact card_le_maxCard_range hk (ha.trans (range_mono h)) hf

private theorem exists_large_lattice_sphere (n m : ℕ) :
    ∃ r, m^n ≤ (n*(m-1)^2+1) * (Behrend.sphere n m r).card := by
  obtain ⟨r,_,hs⟩ := exists_large_translatedShell (Behrend.box n m)
    (fun x => ∑ i, x i ^ 2) {0} (R := 0) (fun _ hx => Behrend.sum_sq_le_of_mem_box hx)
    (by simp)
  refine ⟨r, ?_⟩
  simpa [translatedShell, Behrend.sphere, eq_comm] using hs

private theorem shellWidth_le {n m : ℕ} (hm : 0 < m) : shellWidth n m ≤ (2*m)^n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := Behrend.sum_lt (n := n) (d := d)
  have hbase : 2*(d+1)-1 = 2*d+1 := by omega
  simp only [shellWidth, hbase]
  exact (Nat.succ_le_of_lt h).trans (Nat.pow_le_pow_left (by omega) _)

private theorem rankin_positive (n m e p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    m^n * p^e ≤ (e*(p-1)^2+1) * (n*(m-1)^2+(4*p)^e+1) *
      Set.IsAPOfLengthFree.maxCard 5 ((2*m)^n) := by
  obtain ⟨r,hs⟩ := exists_large_lattice_sphere e p
  let A := quadraticSeed e p r
  have hb : ∀ a ∈ A, a ≤ (4*p)^e := by
    intro a ha
    exact (lt_pow_of_mem_quadraticSeed e p r hp ha).le.trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hc : p^e ≤ (e*(p-1)^2+1)*A.card := by rwa [card_quadraticSeed e p r hp]
  have houter := rankin_shell_bound n m _ (quadFree5_quadraticSeed e p r hp) hb
  have hwidth := maxCard_mono_interval (k := 5) (by decide) (shellWidth_le (n := n) hm)
  calc
    _ ≤ m^n * ((e*(p-1)^2+1)*A.card) := Nat.mul_le_mul_left _ hc
    _ = (e*(p-1)^2+1) * (m^n*A.card) := by ring
    _ ≤ (e*(p-1)^2+1) * ((n*(m-1)^2+(4*p)^e+1)*Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m)) :=
      Nat.mul_le_mul_left _ houter
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwidth)

/-- For every choice of box dimensions and digit widths, first take a large
sphere in the e-dimensional box, then use its encoded radii in the n-dimensional box. -/
theorem rankin_two_stage (n m e p : ℕ) (hp : 0 < p) :
    m^n * p^e ≤ (e*(p-1)^2+1) * (n*(m-1)^2+(4*p)^e+1) *
      Set.IsAPOfLengthFree.maxCard 5 ((2*m)^n) := by
  by_cases hm : 0 < m
  · exact rankin_positive n m e p hm hp
  · obtain rfl : m = 0 := by omega
    cases n with
    | succ n => simp
    | zero => simpa using rankin_positive 0 1 e p (by decide) hp

end Erdos142Work
