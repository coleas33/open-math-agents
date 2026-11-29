import Erdos142Work.RankinRecurrence

/-! Bounds for the two-stage Rankin construction with an expanded inner digit box. -/
namespace Erdos142Work

/-- With `t` outer digits and `2*t` inner digits, an inner digit width of
`2^(t+5)` keeps the number of translated shells within twice the inner encoding range. -/
theorem rankin_adaptive_box (t u : ℕ) (ht : 0 < t) (hu : u ≤ t^2+6*t) :
    2^(u*t) ≤ 2^(7*t+12) * Set.IsAPOfLengthFree.maxCard 5 (2^((u+1)*t)) := by
  let p := (2 : ℕ)^(t+5)
  have base := rankin_two_stage t (2^u) (2*t) p (by dsimp [p]; positivity)
  have ambient : (2*2^u : ℕ)^t = 2^((u+1)*t) := by rw [pow_mul, pow_succ']
  rw [← pow_mul, ambient] at base
  have ht₂ : t < 2^t := Nat.lt_two_pow_self
  have inner : 2*t*(p-1)^2+1 ≤ (2:ℕ)^(3*t+11) := by
    have h := Nat.mul_le_mul_left (2*t) (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)
    have hp : 0 < p^2 := by dsimp [p]; positivity
    calc
      _ ≤ (2*t+1)*p^2 := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2^(t+1)*p^2 := Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
      _ = _ := by dsimp [p]; rw [← pow_mul, ← pow_add]; congr 1; ring
  have support : t*(2^u-1)^2+1 ≤ (4*p)^(2*t) := by
    have h := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (Nat.sub_le (2^u) 1) 2)
    have hm : 0 < ((2:ℕ)^u)^2 := by positivity
    calc
      _ ≤ (t+1)*(2^u)^2 := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2^t*(2^u)^2 := Nat.mul_le_mul_right _ ht₂
      _ = 2^(t+u*2) := by rw [pow_add, pow_mul]
      _ < 2^((2+(t+5))*(2*t)) := Nat.pow_lt_pow_right (by decide) (by nlinarith only [hu, ht])
      _ = _ := by dsimp [p]; rw [pow_mul, pow_add]; norm_num
  have encoded : (4*p)^(2*t) = (2:ℕ)^(4*t) * p^(2*t) := by
    have four : (4:ℕ)^(2*t) = 2^(4*t) := by
      calc
        _ = ((2:ℕ)^2)^(2*t) := by norm_num
        _ = 2^(2*(2*t)) := (pow_mul _ _ _).symm
        _ = _ := by congr 1; ring
    rw [mul_pow, four]
  have outer : t*(2^u-1)^2+(4*p)^(2*t)+1 ≤ (2:ℕ)^(4*t+1)*p^(2*t) := by
    calc
      _ ≤ (4*p)^(2*t)*2 := by omega
      _ = _ := by rw [encoded, pow_succ]; ring
  have loss := Nat.mul_le_mul inner outer
  have rearrange : (2:ℕ)^(3*t+11) * (2^(4*t+1)*p^(2*t)) = p^(2*t)*2^(7*t+12) := by
    rw [← mul_assoc, ← pow_add, show 3*t+11+(4*t+1) = 7*t+12 by omega, mul_comm]
  rw [rearrange] at loss
  have h := base.trans (Nat.mul_le_mul_right _ loss)
  rw [mul_comm (2^(u*t)), mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by dsimp [p]; positivity)

end Erdos142Work
