import Erdos142Work.ProgressionProduct
import Mathlib.Algebra.Field.ZMod

/-! A prime radix can use every digit except one when the forbidden progression
has at least as many terms as the radix. -/

namespace Erdos142Work
open Finset

/-- The low digits exclude every modular progression with nonzero step, including
steps whose order is smaller than k. This condition is decidable for a specified radix. -/
def CyclicFree (p k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x s : ZMod p, (∀ i : Fin k, (x + (i.val : ZMod p) * s).val ∈ A) → s = 0

/-- A modular certificate for the low digits lifts to an ordinary progression-free product. -/
theorem free_cyclic_blocks {p k : ℕ} (hp : 0 < p) (hk : 2 ≤ k)
    {A C : Finset ℕ} (hA : A ⊆ range p) (hcy : CyclicFree p k A)
    (cf : Free k C) : Free k (blocks p A C) := by
  classical
  intro f d hf hd
  have mems (i : ℕ) (hi : i < k) : f i % p ∈ A ∧ f i / p ∈ C := by
    obtain ⟨⟨u,v⟩,h,he⟩ := mem_image.mp (hf i hi)
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hup := mem_range.mp (hA hu)
    change u + p * v = f i at he
    rw [← he]
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hup, Nat.add_mul_div_left u v hp,
      Nat.div_eq_of_lt hup] using And.intro hu hv
  have affine (i : ℕ) (hi : i < k) : (f i : ZMod p) = f 0 + i * (d : ZMod p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := congrArg (Int.castRingHom (ZMod p)) (hd i hi)
      change (((f (i+1) : ℤ) - f i : ℤ) : ZMod p) = (d : ZMod p) at h
      push_cast at h ⊢
      rw [ih (by omega)] at h
      linear_combination h
  have dz : (d : ZMod p) = 0 := hcy (f 0) d (by
    intro i
    rw [← affine i i.isLt, ZMod.val_natCast]
    exact (mems i i.isLt).1)
  have residue (i : ℕ) (hi : i < k) : f i % p = f 0 % p := by
    have he : (f i : ZMod p) = f 0 := by simp [affine i hi, dz]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val he
  have scaled (i : ℕ) (hi : i + 1 < k) :
      (p : ℤ) * ((f (i+1) / p : ℕ) - ((f i / p : ℕ) : ℤ)) = d := by
    have decomp (j : ℕ) (hj : j < k) :
        ((f 0 % p : ℕ) : ℤ) + p * ((f j / p : ℕ) : ℤ) = f j := by
      rw [← residue j hj]
      exact_mod_cast Nat.mod_add_div (f j) p
    linear_combination decomp (i+1) hi - decomp i (by omega) + hd i hi
  let step : ℤ := ((f 1 / p : ℕ) : ℤ) - (f 0 / p : ℕ)
  have first : (p : ℤ) * step = d := scaled 0 (by omega)
  have hz : step = 0 := cf (fun j => f j / p) step (fun i hi => (mems i hi).2) (by
    intro i hi
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0) ((scaled i hi).trans first.symm))
  simpa [hz] using first.symm

/-- With at least p terms and prime modulus p, a nonconstant progression visits
every residue. Omitting a single digit certifies the low alphabet. -/
theorem cyclicFree_prime {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k) {A : Finset ℕ}
    {a : ℕ} (ha : a < p) (hmiss : a ∉ A) : CyclicFree p k A := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro x s hall
  by_contra hn
  let u : ZMod p := ((a : ZMod p) - x) / s
  have hit := hall ⟨u.val, lt_of_lt_of_le u.val_lt hpk⟩
  change (x + (u.val : ZMod p) * s).val ∈ A at hit
  rw [ZMod.natCast_zmod_val, show u * s = (a : ZMod p) - x from div_mul_cancel₀ _ hn,
    add_sub_cancel, ZMod.val_natCast_of_lt ha] at hit
  exact hmiss hit

theorem free_prime_blocks {p k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    {A C : Finset ℕ} (hA : A ⊆ range p) {a : ℕ} (ha : a < p) (hmiss : a ∉ A)
    (cf : Free k C) : Free k (blocks p A C) :=
  free_cyclic_blocks hp.pos (hp.two_le.trans hpk) hA (cyclicFree_prime hp hpk ha hmiss) cf

end Erdos142Work
