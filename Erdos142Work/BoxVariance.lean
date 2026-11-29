import Erdos142Work.ShellCount

/-! Exact second moment of the squared norm on a finite digit box. -/
namespace Erdos142Work
open Finset

private def coordinateSum {d m : ℕ} (g : Fin m → ℤ) (x : Fin d → Fin m) : ℤ :=
  ∑ i, g (x i)

private theorem coordinateSum_cons {d m : ℕ} (g : Fin m → ℤ) (a : Fin m) (v : Fin d → Fin m) :
    coordinateSum g (Fin.cons a v) = g a + coordinateSum g v := by
  simp [coordinateSum, Fin.sum_univ_succ]

private theorem split_tuple_sum {d m : ℕ} (h : (Fin (d+1) → Fin m) → ℤ) :
    (∑ x, h x) = ∑ a : Fin m, ∑ v : Fin d → Fin m, h (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin m)).sum_comp h, Fintype.sum_prod_type]
  rfl

/-- For an arbitrary centered digit weight, the mixed products of distinct
coordinates sum to zero and the box variance is additive in the dimension. -/
private theorem coordinate_moments {m : ℕ} (g : Fin m → ℤ) (V : ℤ)
    (hz : ∑ j, g j = 0) (hV : ∑ j, (g j)^2 = m * V) (d : ℕ) :
    (∑ x : Fin d → Fin m, coordinateSum g x) = 0 ∧
    (∑ x : Fin d → Fin m, (coordinateSum g x)^2) = (m : ℤ)^d * d * V := by
  induction d with
  | zero => simp [coordinateSum]
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have oneRow (a : Fin m) :
        (∑ x : Fin d → Fin m, (g a + coordinateSum g x)^2) =
          (m : ℤ)^d * (g a)^2 + (m : ℤ)^d*d*V := by
      calc
        _ = ∑ x : Fin d → Fin m, ((g a)^2 + (2*g a)*coordinateSum g x + (coordinateSum g x)^2) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by simp [sum_add_distrib, ← mul_sum, h₁, h₂]
    constructor
    · rw [split_tuple_sum]
      simp [coordinateSum_cons, sum_add_distrib, h₁, ← mul_sum, hz]
    · rw [split_tuple_sum]
      simp only [coordinateSum_cons, oneRow]
      simp only [sum_add_distrib, ← mul_sum, hV, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      rw [pow_succ (m : ℤ) d]
      ring

private def squareSum (m : ℕ) : ℤ := ∑ j : Fin m, (j.val : ℤ)^2

private def centeredDigit {m : ℕ} (j : Fin m) : ℤ := (m : ℤ) * (j.val : ℤ)^2 - squareSum m

private theorem centeredDigit_sum (m : ℕ) : ∑ j : Fin m, centeredDigit j = 0 := by
  simp [centeredDigit, sum_sub_distrib, ← mul_sum, squareSum]

private theorem centeredDigit_sq_sum (m : ℕ) :
    ∑ j : Fin m, (centeredDigit j)^2 =
      (m : ℤ) * ((m : ℤ) * (∑ j : Fin m, (j.val : ℤ)^4) - (squareSum m)^2) := by
  calc
    _ = ∑ j : Fin m, ((m : ℤ)^2 * (j.val : ℤ)^4 -
          (2*m*squareSum m : ℤ) * (j.val : ℤ)^2 + (squareSum m)^2) := by
      apply sum_congr rfl
      intro j _
      unfold centeredDigit
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold squareSum
      ring

private theorem coordinateSum_centered {d m : ℕ} (x : Fin d → Fin m) :
    coordinateSum centeredDigit x = (m : ℤ) * digitBoxRadiusSq x - d * squareSum m := by
  simp [coordinateSum, centeredDigit, digitBoxRadiusSq, sum_sub_distrib, ← mul_sum]

/-- Exact centered second moment, with the mean scaled by m to avoid division. -/
theorem box_centered_sum_eq (d m : ℕ) :
    (∑ x : Fin d → Fin m, ((m : ℤ) * (digitBoxRadiusSq x : ℤ) -
      (d : ℤ) * ∑ j : Fin m, (j.val : ℤ)^2)^2) =
    (m : ℤ)^d * d * ((m : ℤ) * (∑ j : Fin m, (j.val : ℤ)^4) -
      (∑ j : Fin m, (j.val : ℤ)^2)^2) := by
  simpa only [coordinateSum_centered, squareSum] using
    (coordinate_moments (@centeredDigit m) _ (centeredDigit_sum m) (centeredDigit_sq_sum m) d).2

/-- A uniform bound on the second moment of the centered squared radius. -/
theorem box_centered_sum_le (d m : ℕ) :
    (∑ x : Fin d → Fin m, ((m : ℤ) * (digitBoxRadiusSq x : ℤ) -
      (d : ℤ) * ∑ j : Fin m, (j.val : ℤ)^2)^2) ≤
    (m : ℤ)^d * d * (m : ℤ)^2 * ((m-1 : ℕ) : ℤ)^4 := by
  have hsum : (∑ j : Fin m, (j.val : ℤ)^4) ≤ (m : ℤ) * ((m-1 : ℕ) : ℤ)^4 := by
    calc
      _ ≤ ∑ _j : Fin m, ((m-1 : ℕ) : ℤ)^4 := by
        apply sum_le_sum
        intro j _
        exact_mod_cast Nat.pow_le_pow_left (by have := j.isLt; omega : j.val ≤ m-1) 4
      _ = _ := by simp
  rw [box_centered_sum_eq]
  calc
    _ ≤ (m : ℤ)^d * d * ((m : ℤ) * ((m : ℤ) * ((m-1 : ℕ) : ℤ)^4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ m)
      linarith [sq_nonneg (∑ j : Fin m, (j.val : ℤ)^2)]
    _ = _ := by ring

end Erdos142Work
