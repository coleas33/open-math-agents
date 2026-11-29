import Erdos142Work.QuadraticSphere
import Erdos142Work.ShellCount
import Erdos142Work.Extremal
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The second stage of the five-term construction. A quadratic-free set of
squared radii selects several spheres in a digit box. Encoding these points
gives an ordinary five-term-progression-free set of integers. -/
namespace Erdos142Work
open Finset

/-- The zero-based encoded box fits in an interval of this width. -/
def shellWidth (n m : ℕ) := (∑ i : Fin n, (m-1)*(2*m-1)^(i:ℕ)) + 1

private def level {n : ℕ} (x : Fin n → ℕ) := ∑ i, x i ^ 2

private def liftDigits {n : ℕ} (x : Fin n → ℕ) : Fin n → ℤ := fun i => x i

private theorem normSq_lift {n : ℕ} (x : Fin n → ℕ) : normSq (liftDigits x) = (level x : ℤ) := by
  simp [level, normSq, liftDigits]

private theorem midpoint_digits {n m : ℕ} {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.box n m) (hy : y ∈ Behrend.box n m) (hz : z ∈ Behrend.box n m)
    (he : Behrend.map (2*m-1) x + Behrend.map (2*m-1) z =
      Behrend.map (2*m-1) y + Behrend.map (2*m-1) y) :
    liftDigits x + liftDigits z = liftDigits y + liftDigits y := by
  have bound {a b : Fin n → ℕ} (ha : a ∈ Behrend.box n m) (hb : b ∈ Behrend.box n m) :
      ∀ i, (a+b) i < 2*m-1 := by
    intro i
    have := Behrend.mem_box.mp ha i
    have := Behrend.mem_box.mp hb i
    change a i + b i < _
    omega
  have eq := Behrend.map_injOn (bound hx hz) (bound hy hy) (by simpa only [map_add] using he)
  funext i
  change (x i : ℤ) + z i = (y i : ℤ) + y i
  exact_mod_cast (congrFun eq i : x i + z i = y i + y i)

/-- The length-five progression in the encoded box would induce a quadratic
progression among its squared radii. A translate of a quadratic-free set rules it out. -/
theorem free_translated_spheres {n m R s : ℕ} {A : Finset ℕ} (hA : QuadFree5 (A : Set ℕ)) :
    Free 5 ((translatedShell (Behrend.box n m) (fun x => ∑ i, x i ^ 2) A R s).image
      (Behrend.map (2*m-1))) := by
  intro f d hf hd
  have pick (i : ℕ) (hi : i < 5) :
      ∃ x ∈ Behrend.box n m, ∃ t ∈ A, s+t = level x + R ∧ Behrend.map (2*m-1) x = f i := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (hf i hi)
    obtain ⟨hb,t,ht,ht'⟩ := mem_filter.mp hx
    exact ⟨x,hb,t,ht,ht',he⟩
  obtain ⟨x₀,b₀,t₀,h₀,e₀,f₀⟩ := pick 0 (by decide)
  obtain ⟨x₁,b₁,t₁,h₁,e₁,f₁⟩ := pick 1 (by decide)
  obtain ⟨x₂,b₂,t₂,h₂,e₂,f₂⟩ := pick 2 (by decide)
  obtain ⟨x₃,b₃,t₃,h₃,e₃,f₃⟩ := pick 3 (by decide)
  obtain ⟨x₄,b₄,t₄,h₄,e₄,f₄⟩ := pick 4 (by decide)
  have mid (i : ℕ) (hi : i+2 < 5) : f i + f (i+2) = f (i+1) + f (i+1) := by
    have e := hd i (by omega)
    have e' := hd (i+1) hi
    change (f (i+2) : ℤ) - f (i+1) = d at e'
    omega
  have m₁ := midpoint_digits b₀ b₁ b₂ (by rw [f₀,f₁,f₂]; exact mid 0 (by decide))
  have m₂ := midpoint_digits b₁ b₂ b₃ (by rw [f₁,f₂,f₃]; exact mid 1 (by decide))
  have m₃ := midpoint_digits b₂ b₃ b₄ (by rw [f₂,f₃,f₄]; exact mid 2 (by decide))
  obtain ⟨hq,hconst⟩ := linear_norms m₁ m₂ m₃
  simp only [Quad5, normSq_lift] at hq
  obtain ⟨l₁,l₂,_,_⟩ := hA h₀ h₁ h₂ h₃ h₄ (by constructor <;> omega)
  have eq := hconst (by rw [normSq_lift,normSq_lift]; omega) (by rw [normSq_lift,normSq_lift]; omega)
  have hv : x₀ = x₁ := funext fun i => Int.ofNat_inj.mp (congrFun eq i)
  have ef : f 0 = f 1 := f₀.symm.trans ((congrArg (Behrend.map _) hv).trans f₁)
  have h := hd 0 (by decide)
  simpa [ef] using h.symm

/-- The number of lattice points in any selected union of spheres is a lower
bound for the one-based extremal number in the original Erdős problem. -/
theorem card_translated_spheres_le {n m R s : ℕ} {A : Finset ℕ} (hA : QuadFree5 (A : Set ℕ)) :
    (translatedShell (Behrend.box n m) (fun x => ∑ i, x i ^ 2) A R s).card ≤
      Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m) := by
  let S := translatedShell (Behrend.box n m) (fun x => ∑ i, x i ^ 2) A R s
  have sub : S ⊆ Behrend.box n m := filter_subset _ _
  have hi : Set.InjOn (Behrend.map (2*m-1)) (S : Set (Fin n → ℕ)) := by
    apply Behrend.map_injOn.mono
    intro x hx i
    have := Behrend.mem_box.mp (sub hx) i
    omega
  have he : (S.image (Behrend.map (2*m-1))).card = S.card := card_image_of_injOn hi
  rw [← show (S.image (Behrend.map (2*m-1))).card =
    (translatedShell (Behrend.box n m) (fun x => ∑ i, x i ^ 2) A R s).card from he]
  apply card_le_maxCard_range (by decide : 2 ≤ 5) _ (free_translated_spheres hA)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (Nat.lt_succ_of_le (Behrend.map_le_of_mem_box (sub hx)))

/-- Finite union-of-spheres bound with the full translate-count denominator. -/
theorem rankin_shell_bound (n m R : ℕ) {A : Finset ℕ} (hA : QuadFree5 (A : Set ℕ))
    (hR : ∀ a ∈ A, a ≤ R) :
    m^n * A.card ≤ (n*(m-1)^2 + R + 1) * Set.IsAPOfLengthFree.maxCard 5 (shellWidth n m) := by
  obtain ⟨s,_,hs⟩ := exists_large_translatedShell (Behrend.box n m) (fun x => ∑ i, x i ^ 2) A
    (fun _ hx => Behrend.sum_sq_le_of_mem_box hx) hR
  rw [Behrend.card_box] at hs
  exact hs.trans (Nat.mul_le_mul_left _ (card_translated_spheres_le (s := s) hA))

end Erdos142Work
