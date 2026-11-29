import Erdos142Work.RankinRecurrence

/-! Explicit parameter choices for the two digit boxes in the five-term Rankin bound. -/
namespace Erdos142Work
local notation "r₅" => Set.IsAPOfLengthFree.maxCard 5

private theorem pow2_mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

/-- Choose t outer digits and 2t inner digits. The interval of exponents u
allows the outer box to adapt to an arbitrary target length. -/
theorem rankin_power_box (t u : ℕ) (ht : 0 < t) (hu : u ≤ t^2+6*t) :
    2^(u*t) ≤ 2^(24*t) * r₅ (2^((u+1)*t)) := by
  have base := rankin_two_stage t (2^u) (2*t) (2^t) (by positivity)
  have seed : (2^t : ℕ)^(2*t) = 2^(2*t^2) := by rw [← pow_mul]; congr 1; ring
  have ambient : (2*2^u : ℕ)^t = 2^((u+1)*t) := by rw [pow_mul, pow_succ']
  rw [← pow_mul, seed, ambient] at base
  have inner : 2*t*(2^t-1)^2+1 ≤ (2:ℕ)^(5*t) := by
    have h₁ := Nat.mul_le_mul_left (2*t) (Nat.pow_le_pow_left (Nat.sub_le (2^t) 1) 2)
    have hr : 0 < (2^t : ℕ)^2 := by positivity
    calc
      _ ≤ (2*t+1)*(2^t)^2 := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2^(3*t)*(2^t)^2 := Nat.mul_le_mul_right _ (by
        have h : 3*t < 2^(3*t) := Nat.lt_two_pow_self
        omega)
      _ = 2^(5*t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  let T := (2:ℕ)^(2*t^2+13*t)
  have hm : t*(2^u-1)^2 ≤ T := by
    calc
      _ ≤ 2^t*(2^u)^2 := Nat.mul_le_mul (Nat.lt_two_pow_self : t < 2^t).le
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact pow2_mono (by omega)
  have hs : (4*2^t : ℕ)^(2*t) ≤ T := by
    have e : (4*2^t : ℕ) = 2^(2+t) := by rw [pow_add]; norm_num
    rw [e, ← pow_mul]
    apply pow2_mono
    nlinarith only [ht]
  have hT : 0 < T := by dsimp [T]; positivity
  have outer : t*(2^u-1)^2+(4*2^t)^(2*t)+1 ≤ (2:ℕ)^(2*t^2+16*t) := by
    calc
      _ ≤ T*4 := by omega
      _ = 2^(2*t^2+13*t+2) := by rw [pow_add]; rfl
      _ ≤ _ := pow2_mono (by omega)
  have loss : 2^(5*t) * 2^(2*t^2+16*t) ≤ (2:ℕ)^(2*t^2) * 2^(24*t) := by
    rw [← pow_add, ← pow_add]
    exact pow2_mono (by omega)
  have hh := base.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul inner outer).trans loss))
  rw [mul_comm (2^(u*t)), mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

end Erdos142Work
