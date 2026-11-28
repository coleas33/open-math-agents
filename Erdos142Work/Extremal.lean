import Erdos142Work.ProgressionProduct

/-! Extremal cardinalities on one-based intervals for Erdős problem 142. -/
namespace Erdos142Work

open Finset

private abbrev admissibleCards (k N : ℕ) : Set ℕ :=
  {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}

private theorem admissibleCards_bdd (k N : ℕ) : BddAbove (admissibleCards k N) := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hs, _, rfl⟩
  exact (card_le_card hs).trans_eq (Nat.card_Icc _ _)

private theorem free_shift_iff {k : ℕ} {A : Finset ℕ} :
    Free k (A.image Nat.succ) ↔ Free k A := by
  constructor
  · intro h f d hf hd
    apply h (fun i => (f i).succ) d
    · intro i hi
      exact mem_image_of_mem _ (hf i hi)
    · intro i hi
      simpa using hd i hi
  · intro h f d hf hd
    have mem (i : ℕ) (hi : i < k) : f i - 1 ∈ A ∧ 1 ≤ f i := by
      obtain ⟨a, ha, heq⟩ := mem_image.mp (hf i hi)
      rw [← heq]
      exact ⟨by simpa using ha, by omega⟩
    apply h (fun i => f i - 1) d (fun i hi => (mem i hi).1)
    intro i hi
    have him := (mem i (by omega)).2
    have hin := (mem (i+1) hi).2
    have hdiff := hd i hi
    omega

/-- A largest admissible set can be indexed by digits starting at zero. -/
theorem exists_maxCard_range {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A ⊆ range N, Free k A ∧ A.card = Set.IsAPOfLengthFree.maxCard k N := by
  have hfree : Free k ∅ := by
    intro f d hf _
    exact False.elim (notMem_empty _ (hf 0 (by omega)))
  have hne : (admissibleCards k N).Nonempty :=
    ⟨0, ∅, empty_subset _, apFree_of_free hk hfree, rfl⟩
  obtain ⟨S, hS, hSf, hCard⟩ := Nat.sSup_mem hne (admissibleCards_bdd k N)
  let A := S.image (fun x => x-1)
  have hs : A.image Nat.succ = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨s, hmem, rfl⟩ := mem_image.mp ha
      have hpos := (mem_Icc.mp (hS hmem)).1
      change (s-1).succ ∈ S
      rwa [show (s-1).succ = s by omega]
    · intro hx
      have hpos := (mem_Icc.mp (hS hx)).1
      exact mem_image.mpr ⟨x-1, mem_image_of_mem _ hx, by omega⟩
  have hAf : Free k (A.image Nat.succ) := by rw [hs]; exact free_of_apFree hk hSf
  refine ⟨A, ?_, free_shift_iff.mp hAf, ?_⟩
  · intro a ha
    obtain ⟨s, hmem, rfl⟩ := mem_image.mp ha
    have hbounds := mem_Icc.mp (hS hmem)
    exact mem_range.mpr (by omega)
  · calc A.card = (A.image Nat.succ).card := (card_image_of_injective _ Nat.succ_injective).symm
         _ = S.card := congrArg Finset.card hs
         _ = _ := hCard

/-- Any progression-free set of digits in a range bounds the official extremal number. -/
theorem card_le_maxCard_range {k N : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ range N) (hf : Free k A) : A.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  apply le_csSup (admissibleCards_bdd k N)
  refine ⟨A.image Nat.succ, ?_, apFree_of_free hk (free_shift_iff.mpr hf), ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have := mem_range.mp (hA ha)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · exact card_image_of_injective _ Nat.succ_injective

/-- At radix 2m − 1, extremal digit sets multiply inside the stated interval. -/
theorem maxCard_mul_le {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (n : ℕ) :
    Set.IsAPOfLengthFree.maxCard k m * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k ((2*m-1)*(n-1)+m) := by
  obtain ⟨A, hA, hf, hc⟩ := exists_maxCard_range hk m
  obtain ⟨C, hC, hcf, hcc⟩ := exists_maxCard_range hk n
  rw [← hc, ← hcc, ← card_blocks hm (le_rfl : 2*m-1 ≤ 2*m-1) hA]
  exact card_le_maxCard_range hk (blocks_subset hA hC) (free_blocks hk hm le_rfl hA hf hcf)

/-- Repeated use of the same extremal digit set gives an exact finite-scale bound. -/
theorem maxCard_pow_le {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (d : ℕ) :
    Set.IsAPOfLengthFree.maxCard k m ^ d ≤
      Set.IsAPOfLengthFree.maxCard k (((2*m-1)^d + 1)/2) := by
  let B := 2*m-1
  have hb : B+1 = 2*m := by dsimp [B]; omega
  have witness (j : ℕ) : ∃ L : ℕ, 0 < L ∧ 2*L = B^j+1 ∧
      Set.IsAPOfLengthFree.maxCard k m ^ j ≤ Set.IsAPOfLengthFree.maxCard k L := by
    induction j with
    | zero =>
      refine ⟨1, by decide, by simp, ?_⟩
      have hfree : Free k {0} := by
        intro f e hf he
        have h0 : f 0 = 0 := mem_singleton.mp (hf 0 (by omega))
        have h1 : f 1 = 0 := mem_singleton.mp (hf 1 (by omega))
        simpa [h0, h1] using (he 0 (by omega)).symm
      have hsub : ({0} : Finset ℕ) ⊆ range 1 := by simp
      simpa using card_le_maxCard_range hk hsub hfree
    | succ j ih =>
      obtain ⟨L, hl, hsize, hbound⟩ := ih
      refine ⟨B*(L-1)+m, by omega, ?_, ?_⟩
      · have hprev : 2*(L-1)+1 = B^j := by omega
        calc 2*(B*(L-1)+m) = B*(2*(L-1)+1)+1 := by nlinarith only [hb]
             _ = B^(j+1)+1 := by rw [hprev, pow_succ, mul_comm B]
      · rw [pow_succ, mul_comm]
        exact (Nat.mul_le_mul_left _ hbound).trans (maxCard_mul_le hk hm L)
  obtain ⟨L, _, hl, hbound⟩ := witness d
  have hlen : ((2*m-1)^d+1)/2 = L := by change (B^d+1)/2 = L; omega
  simpa [hlen] using hbound

end Erdos142Work
