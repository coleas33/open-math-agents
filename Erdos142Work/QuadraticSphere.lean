import Mathlib.Tactic

/-! Five-term quadratic progressions and integer lattice spheres, following the
degree-doubling step of Rankin's construction. Finite differences allow rational
polynomial coefficients and repeated entries. -/
namespace Erdos142Work

/-- Both third differences vanish. This test uses just addition, including for natural digits. -/
def Quad5 {α : Type*} [AddCommMonoid α] (a b c u v : α) : Prop :=
  a + c + c + c = u + b + b + b ∧ b + u + u + u = v + c + c + c

/-- Every five-term quadratic progression in this set is constant. -/
def QuadFree5 {α : Type*} [AddCommMonoid α] (S : Set α) : Prop :=
  ∀ ⦃a b c u v⦄, a ∈ S → b ∈ S → c ∈ S → u ∈ S → v ∈ S →
    Quad5 a b c u v → a = b ∧ b = c ∧ c = u ∧ u = v

/-- Squared Euclidean norm of an integer lattice vector. -/
def normSq {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ i, x i ^ 2

private theorem normSq_eq_zero {n : ℕ} {x : Fin n → ℤ} (h : normSq x = 0) :
    ∀ i, x i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i))).mp h
  intro i
  simpa [sq] using hz i (Finset.mem_univ i)

private theorem quad_at {n : ℕ} {a b c u v : Fin n → ℤ} (h : Quad5 a b c u v) (i : Fin n) :
    u i = a i - 3*b i + 3*c i ∧ v i = 3*a i - 8*b i + 6*c i := by
  have h₁ := congrFun h.1 i
  have h₂ := congrFun h.2 i
  simp only [Pi.add_apply] at h₁ h₂
  omega

/-- The fourth difference of squared lengths is six times the squared length
of the vector second difference, with no divisibility assumptions on that difference. -/
theorem fourth_diff_normSq {n : ℕ} {a b c u v : Fin n → ℤ} (h : Quad5 a b c u v) :
    normSq v - 4*normSq u + 6*normSq c - 4*normSq b + normSq a =
      6 * normSq (fun i => c i - 2*b i + a i) := by
  unfold normSq
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(quad_at h i).1, (quad_at h i).2]
  ring

private theorem second_diff_normSq {n : ℕ} {a b c : Fin n → ℤ} (hm : ∀ i, c i = 2*b i - a i) :
    normSq c - 2*normSq b + normSq a = 2 * normSq (fun i => b i - a i) := by
  unfold normSq
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hm i]
  ring

/-- A lattice sphere contains only constant five-term quadratic progressions. -/
theorem quadFree5_sphere (n : ℕ) (r : ℤ) :
    QuadFree5 {x : Fin n → ℤ | normSq x = r} := by
  intro a b c u v ha hb hc hu hv hq
  change normSq a = r at ha
  change normSq b = r at hb
  change normSq c = r at hc
  change normSq u = r at hu
  change normSq v = r at hv
  have hf := fourth_diff_normSq hq
  rw [ha,hb,hc,hu,hv] at hf
  have hsec := normSq_eq_zero (x := fun i => c i - 2*b i + a i) (by omega)
  have hm (i) : c i = 2*b i - a i := by have := hsec i; omega
  have hs := second_diff_normSq hm
  rw [ha,hb,hc] at hs
  have hstep := normSq_eq_zero (x := fun i => b i - a i) (by omega)
  have eqs (i) : a i = b i ∧ b i = c i ∧ c i = u i ∧ u i = v i := by
    obtain ⟨h₁,h₂⟩ := quad_at hq i
    have := hstep i
    have := hm i
    omega
  exact ⟨funext (fun i => (eqs i).1), funext (fun i => (eqs i).2.1),
    funext (fun i => (eqs i).2.2.1), funext (fun i => (eqs i).2.2.2)⟩

/-- The squared norms of five equally spaced lattice points lie in a quadratic progression.
If all the norms agree, the step vanishes. -/
theorem linear_norms {n : ℕ} {a b c u v : Fin n → ℤ}
    (h₁ : a+c = b+b) (h₂ : b+u = c+c) (h₃ : c+v = u+u) :
    Quad5 (normSq a) (normSq b) (normSq c) (normSq u) (normSq v) ∧
    (normSq a = normSq b → normSq b = normSq c → a = b) := by
  have affine (i : Fin n) : c i = 2*b i-a i ∧
      u i = 3*b i-2*a i ∧ v i = 4*b i-3*a i := by
    have e₁ := congrFun h₁ i
    have e₂ := congrFun h₂ i
    have e₃ := congrFun h₃ i
    simp only [Pi.add_apply] at e₁ e₂ e₃
    omega
  constructor
  · constructor <;> unfold normSq <;> simp only [← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _
    · rw [(affine i).1, (affine i).2.1]
      ring
    · rw [(affine i).1, (affine i).2.1, (affine i).2.2]
      ring
  · intro ea eb
    have hs := second_diff_normSq (fun i => (affine i).1)
    rw [ea,eb] at hs
    have hz := normSq_eq_zero (x := fun i => b i - a i) (by omega)
    exact funext fun i => by have := hz i; omega

end Erdos142Work
