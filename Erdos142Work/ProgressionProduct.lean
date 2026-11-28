import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic

/-! An interval product construction for sets without k-term arithmetic progressions.
The digits lie in a natural interval; an integer common difference permits either orientation. -/
namespace Erdos142Work
open Finset

/-- Every k-term progression contained in A has zero common difference. -/
def Free (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℕ, ∀ d : ℤ, (∀ i < k, f i ∈ A) →
    (∀ i, i + 1 < k → (f (i+1) : ℤ) - f i = d) → d = 0

/-- The low digit is taken from A and the high digit from C. -/
def blocks (B : ℕ) (A C : Finset ℕ) : Finset ℕ :=
  (A ×ˢ C).image (fun p => p.1 + B * p.2)

private theorem decode {B m : ℕ} (hm : 0 < m) (hB : 2*m-1 ≤ B)
    {A C : Finset ℕ} (hA : A ⊆ range m) {x : ℕ} (hx : x ∈ blocks B A C) :
    x % B ∈ A ∧ x / B ∈ C ∧ x % B < m := by
  obtain ⟨⟨a,c⟩,hp,rfl⟩ := mem_image.mp hx
  rcases mem_product.mp hp with ⟨ha,hc⟩
  have ham := mem_range.mp (hA ha)
  have hab : a < B := by omega
  have hb : 0 < B := by omega
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab, Nat.add_mul_div_left a c hb,
    Nat.div_eq_of_lt hab] using And.intro ha (And.intro hc ham)

/-- A second difference of low digits cannot be a nonzero multiple of B. -/
private theorem digit_diff {B m x y z : ℕ} (hm : 0 < m) (hB : 2*m-1 ≤ B)
    (hx : x % B < m) (hy : y % B < m) (hz : z % B < m)
    (he : (z : ℤ) - y = (y : ℤ) - x) :
    ((z % B : ℕ) : ℤ) - (y % B : ℕ) = ((y % B : ℕ) : ℤ) - (x % B : ℕ) ∧
    ((z / B : ℕ) : ℤ) - (y / B : ℕ) = ((y / B : ℕ) : ℤ) - (x / B : ℕ) := by
  have hxy : x + z = y + y := by omega
  have hmod := congrArg (fun t : ℕ => t % B) hxy
  change (x + z) % B = (y + y) % B at hmod
  rw [Nat.add_mod x z, Nat.add_mod y y] at hmod
  rw [Nat.mod_eq_of_lt (show x % B + z % B < B by omega),
      Nat.mod_eq_of_lt (show y % B + y % B < B by omega)] at hmod
  have hb : 0 < B := by omega
  have hx' := Nat.mod_add_div x B
  have hy' := Nat.mod_add_div y B
  have hz' := Nat.mod_add_div z B
  have hq : B * (x / B + z / B) = B * (y / B + y / B) := by
    simp only [Nat.mul_add]
    omega
  have := Nat.eq_of_mul_eq_mul_left hb hq
  omega

/-- An integer-radix product of two k-progression-free alphabets stays k-progression-free. -/
theorem free_blocks {k m B : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hB : 2*m-1 ≤ B)
    {A C : Finset ℕ} (hA : A ⊆ range m) (af : Free k A) (cf : Free k C) :
    Free k (blocks B A C) := by
  intro f d hf hd
  have mems (i) (hi : i < k) := decode hm hB hA (hf i hi)
  let lo (i : ℕ) := f i % B
  let hi (i : ℕ) := f i / B
  have diff (i : ℕ) (hi2 : i + 2 < k) :=
    digit_diff hm hB (mems i (by omega)).2.2 (mems (i+1) (by omega)).2.2
      (mems (i+2) hi2).2.2 ((hd (i+1) hi2).trans (hd i (by omega)).symm)
  have hsteps (i : ℕ) (h : i+1 < k) :
      (lo (i+1) : ℤ) - lo i = (lo 1 : ℤ) - lo 0 ∧
      (hi (i+1) : ℤ) - hi i = (hi 1 : ℤ) - hi 0 := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := diff i h
      obtain ⟨u,v⟩ := ih (by omega)
      exact ⟨l.trans u,r.trans v⟩
  have zl := af lo _ (fun i hi => (mems i hi).1) (fun i h => (hsteps i h).1)
  have zh := cf hi _ (fun i h => (mems i h).2.1) (fun i h => (hsteps i h).2)
  have l : f 1 % B = f 0 % B := by dsimp [lo] at zl; omega
  have q : f 1 / B = f 0 / B := by dsimp [hi] at zh; omega
  have eq : f 1 = f 0 := by
    calc f 1 = f 1 % B + B * (f 1 / B) := (Nat.mod_add_div _ _).symm
         _ = f 0 := by rw [l,q,Nat.mod_add_div]
  have h := hd 0 (by omega)
  simpa [eq] using h.symm


theorem card_blocks_of_digits {B : ℕ} (hpos : 0 < B)
    {A C : Finset ℕ} (hA : A ⊆ range B) :
    (blocks B A C).card = A.card * C.card := by
  classical
  rw [blocks, card_image_of_injOn, card_product]
  intro ⟨a,c⟩ hp ⟨b,e⟩ hq he
  obtain ⟨ha,_⟩ := mem_product.mp hp
  obtain ⟨hb,_⟩ := mem_product.mp hq
  have ha' := mem_range.mp (hA ha)
  have hb' := mem_range.mp (hA hb)
  change a + B * c = b + B * e at he
  have hmod := congrArg (fun x : ℕ => x % B) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a < B by omega),
    Nat.mod_eq_of_lt (show b < B by omega)] at hmod
  have hmul : B * c = B * e := by omega
  exact Prod.ext hmod (Nat.eq_of_mul_eq_mul_left hpos hmul)

theorem card_blocks {m B : ℕ} (hm : 0 < m) (hB : 2*m-1 ≤ B)
    {A C : Finset ℕ} (hA : A ⊆ range m) :
    (blocks B A C).card = A.card * C.card :=
  card_blocks_of_digits (by omega) (hA.trans (range_mono (by omega)))

theorem blocks_subset {m n B : ℕ} {A C : Finset ℕ}
    (hA : A ⊆ range m) (hC : C ⊆ range n) :
    blocks B A C ⊆ range (B * (n-1) + m) := by
  intro x hx
  obtain ⟨⟨a,c⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hc⟩ := mem_product.mp hp
  have ha' := mem_range.mp (hA ha)
  have hc' := mem_range.mp (hC hc)
  exact mem_range.mpr (by
    dsimp
    have := Nat.mul_le_mul_left B (show c ≤ n-1 by omega)
    omega)

/-- An ordinary progression of positive step in the finite interval contradicts Free. -/
theorem apFree_of_free {k : ℕ} (_hk : 2 ≤ k) {A : Finset ℕ} (h : Free k A) :
    (A : Set ℕ).IsAPOfLengthFree k := by
  intro t hsub ht
  obtain ⟨a,d,hcard,heq⟩ := ht
  have hmem (i : ℕ) (hi : i < k) : a + i*d ∈ A := by
    apply hsub
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hz := h (fun i => a+i*d) d hmem (by
    intro i hi
    push_cast
    ring)
  have hd : d = 0 := by exact_mod_cast hz
  subst d
  have htone : t ⊆ {a} := by
    rw [heq]
    rintro x ⟨i,hi,rfl⟩
    simp
  have hle := ENat.card_le_card_of_injective (Set.inclusion_injective htone)
  simpa [hcard] using hle


private theorem forbid {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : (A : Set ℕ).IsAPOfLengthFree k) {a d : ℕ} (hd : 0 < d)
    (hf : ∀ i < k, a+i*d ∈ A) : False := by
  classical
  let e : ℕ ↪ ℕ := ⟨fun i => a+i*d, fun i j h => by
    dsimp at h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)⟩
  let t := (range k).map e
  have hsub : (t : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact hf i (mem_range.mp hi)
  have hap : (t : Set ℕ).IsAPOfLength k := by
    refine ⟨a,d,?_,?_⟩
    · simp only [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, t, card_map, card_range]
    · ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact ⟨i, by exact_mod_cast mem_range.mp hi, by simp; rfl⟩
      · rintro ⟨i,hi,rfl⟩
        apply mem_map.mpr
        exact ⟨i, mem_range.mpr (by exact_mod_cast hi), by simp; rfl⟩
  have := hA t hsub hap
  have : k ≤ 1 := by exact_mod_cast this
  omega

theorem free_of_apFree {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : (A : Set ℕ).IsAPOfLengthFree k) : Free k A := by
  intro f d hf hd
  have affine (i : ℕ) (hi : i < k) : (f i : ℤ) = f 0 + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hd i hi
      have h' := ih (by omega)
      push_cast
      linarith
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · apply forbid hk hA (a := f (k-1)) (d := (-d).toNat) (by omega)
    intro i hi
    have hlast := affine (k-1) (by omega)
    have hrev := affine (k-1-i) (by omega)
    have hcast : ((k-1-i : ℕ) : ℤ) = (k-1 : ℕ) - (i : ℤ) := by
      rw [Nat.cast_sub (by omega : i ≤ k-1)]
    have hnat : ((-d).toNat : ℤ) = -d := by omega
    have hEq : f (k-1) + i * (-d).toNat = f (k-1-i) := by
      zify
      rw [hnat, hrev, hlast, hcast]
      ring
    rw [hEq]
    exact hf _ (by omega)
  · apply forbid hk hA (a := f 0) (d := d.toNat) (by omega)
    intro i hi
    have heq : f i = f 0 + i*d.toNat := by
      zify
      rw [Int.toNat_of_nonneg hpos.le]
      exact affine i hi
    rw [← heq]
    exact hf _ hi

end Erdos142Work
