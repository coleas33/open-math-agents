import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Erdos142Work.QuadraticSphere

/-! Encode a lattice sphere in a radix large enough to recover sums of four digits. -/
namespace Erdos142Work

/-- The base exceeds the largest sum of four allowable digits. -/
def quadraticSeed (n m r : ℕ) : Finset ℕ :=
  (Behrend.sphere n m r).image (Behrend.map (4*m-3))

private def intDigits {n : ℕ} (x : Fin n → ℕ) : Fin n → ℤ := fun i => (x i : ℤ)

private theorem intDigits_injective {n : ℕ} : Function.Injective (@intDigits n) := by
  intro x y h
  funext i
  exact Int.ofNat_inj.mp (congrFun h i)

private theorem natSphere_quadFree (n m r : ℕ) :
    QuadFree5 (Behrend.sphere n m r : Set (Fin n → ℕ)) := by
  intro a b c u v ha hb hc hu hv h
  have mem {x : Fin n → ℕ} (hx : x ∈ Behrend.sphere n m r) :
      intDigits x ∈ {w | normSq w = (r : ℤ)} := by
    change ∑ i, (x i : ℤ)^2 = (r : ℤ)
    exact_mod_cast (Finset.mem_filter.mp hx).2
  have castSum {x y : Fin n → ℕ} : intDigits (x+y) = intDigits x + intDigits y := by
    funext i
    simp [intDigits]
  have hq : Quad5 (intDigits a) (intDigits b) (intDigits c) (intDigits u) (intDigits v) := by
    exact ⟨by simpa only [castSum] using congrArg intDigits h.1,
           by simpa only [castSum] using congrArg intDigits h.2⟩
  obtain ⟨hab,hbc,hcu,huv⟩ := quadFree5_sphere n (r : ℤ) (mem ha) (mem hb) (mem hc) (mem hu) (mem hv) hq
  exact ⟨intDigits_injective hab,intDigits_injective hbc,intDigits_injective hcu,intDigits_injective huv⟩

private theorem digitsLt {n m r : ℕ} {x : Fin n → ℕ} (hx : x ∈ Behrend.sphere n m r) :
    ∀ i, x i < m := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)

/-- A scalar third-difference equation lifts to its digit-vector equation without carries. -/
private theorem decode_four {n m r : ℕ} (hm : 0 < m) {a b c u : Fin n → ℕ}
    (ha : a ∈ Behrend.sphere n m r) (hb : b ∈ Behrend.sphere n m r)
    (hc : c ∈ Behrend.sphere n m r) (hu : u ∈ Behrend.sphere n m r)
    (h : Behrend.map (4*m-3) a + Behrend.map (4*m-3) c +
          Behrend.map (4*m-3) c + Behrend.map (4*m-3) c =
         Behrend.map (4*m-3) u + Behrend.map (4*m-3) b +
          Behrend.map (4*m-3) b + Behrend.map (4*m-3) b) :
    a+c+c+c = u+b+b+b := by
  have bound {x y : Fin n → ℕ} (hx : x ∈ Behrend.sphere n m r)
      (hy : y ∈ Behrend.sphere n m r) :
      ∀ i, (x+y+y+y) i < 4*m-3 := by
    intro i
    have := digitsLt hx i
    have := digitsLt hy i
    simp only [Pi.add_apply]
    omega
  exact Behrend.map_injOn (bound ha hc) (bound hu hb) (by simpa only [map_add] using h)

theorem quadFree5_quadraticSeed (n m r : ℕ) (hm : 0 < m) :
    QuadFree5 (quadraticSeed n m r : Set ℕ) := by
  intro a b c u v ha hb hc hu hv h
  obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hsb, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, hsc, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨u, hsu, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v, hsv, rfl⟩ := Finset.mem_image.mp hv
  have hq : Quad5 a b c u v :=
    ⟨decode_four hm hsa hsb hsc hsu h.1, decode_four hm hsb hsc hsu hsv h.2⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := natSphere_quadFree n m r hsa hsb hsc hsu hsv hq
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem quadFree5_int_quadraticSeed (n m r : ℕ) (hm : 0 < m) :
    QuadFree5 (((↑) : ℕ → ℤ) '' (quadraticSeed n m r : Set ℕ)) := by
  rintro _ _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ h
  have hq : Quad5 a b c u v := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := quadFree5_quadraticSeed n m r hm ha hb hc hu hv hq
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem card_quadraticSeed (n m r : ℕ) (hm : 0 < m) :
    (quadraticSeed n m r).card = (Behrend.sphere n m r).card := by
  apply Finset.card_image_of_injOn
  apply Behrend.map_injOn.mono
  intro x hx i
  have := digitsLt hx i
  omega

private theorem radix_lt {n B : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i < B) :
    Behrend.map B x < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (x ∘ Fin.succ) (fun i => hx i.succ)
    rw [Behrend.map_succ', pow_succ]
    calc
      _ < B + Behrend.map B (x ∘ Fin.succ) * B := Nat.add_lt_add_right (hx 0) _
      _ = (Behrend.map B (x ∘ Fin.succ) + 1)*B := by ring
      _ ≤ B^n*B := Nat.mul_le_mul_right B h

theorem lt_pow_of_mem_quadraticSeed (n m r : ℕ) (hm : 0 < m) {k : ℕ}
    (hk : k ∈ quadraticSeed n m r) : k < (4*m-3)^n := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
  exact radix_lt x (fun i => by have := digitsLt hx i; omega)

end Erdos142Work
