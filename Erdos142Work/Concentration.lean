import Erdos142Work.ShellBand
import Erdos142Work.BoxVariance

/-! A finite second-moment estimate for the number of squared radius levels
needed to retain half the digit box. -/
namespace Erdos142Work
open Finset

/-- Division-free finite Chebyshev inequality. The center is scaled by m,
so that the actual mean need not be an integer. -/
private theorem half_in_band {α : Type*} [Fintype α] (q : α → ℕ) (m H : ℕ)
    (c : ℤ) (hm : 0 < m) (hH : 0 < H)
    (hvar : 2 * (∑ x, ((m : ℤ) * q x - c)^2) ≤
      (Fintype.card α : ℤ) * ((m:ℤ)*H)^2) :
    ∃ L : ℕ, Fintype.card α ≤ 2 * (univ.filter fun x => L ≤ q x ∧ q x ≤ L+2*H).card := by
  classical
  let K := (m : ℤ) * H
  let good := univ.filter fun x => |(m:ℤ)*q x-c| ≤ K
  let bad := goodᶜ
  have hK : 0 < K := by dsimp [K]; positivity
  have hb : (bad.card : ℤ) * K^2 ≤ ∑ x, ((m : ℤ)*q x-c)^2 := by
    calc
      _ = ∑ _x ∈ bad, K^2 := by simp
      _ ≤ ∑ x ∈ bad, ((m:ℤ)*q x-c)^2 := by
        apply sum_le_sum
        intro x hx
        have hn : K < |(m:ℤ)*q x-c| := by simpa [bad,good] using hx
        simpa only [sq_abs] using (pow_le_pow_left₀ hK.le hn.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)
  have hcount : 2 * bad.card ≤ Fintype.card α := by
    have hmul : (2*(bad.card:ℤ)) * K^2 ≤ (Fintype.card α : ℤ)*K^2 := by
      change 2 * (∑ x, ((m : ℤ) * q x - c)^2) ≤ (Fintype.card α : ℤ) * K^2 at hvar
      linarith only [hb,hvar]
    exact_mod_cast (le_of_mul_le_mul_right hmul (by positivity))
  have hret : Fintype.card α ≤ 2*good.card := by
    have hsplit : bad.card + good.card = Fintype.card α := card_compl_add_card good
    omega
  suffices h : ∃ L : ℕ, good ⊆ univ.filter (fun x => L ≤ q x ∧ q x ≤ L+2*H) by
    obtain ⟨L,hL⟩ := h
    exact ⟨L,hret.trans (Nat.mul_le_mul_left _ (card_le_card hL))⟩
  by_cases hg : good.Nonempty
  · obtain ⟨z,hz,hmin⟩ := good.exists_min_image q hg
    refine ⟨q z, ?_⟩
    intro x hx
    have lo := (abs_le.mp (mem_filter.mp hz).2).1
    have hi := (abs_le.mp (mem_filter.mp hx).2).2
    dsimp [K] at lo hi
    have hmul : (m:ℤ)*q x ≤ m*((q z:ℤ)+2*H) := by linarith only [lo,hi]
    exact mem_filter.mpr ⟨mem_univ _,hmin x hx,by
      exact_mod_cast (le_of_mul_le_mul_left hmul (by exact_mod_cast hm))⟩
  · exact ⟨0, by simp [not_nonempty_iff_eq_empty.mp hg]⟩

private theorem card_band_le_shellBand (d m L U : ℕ) :
    (univ.filter fun v : Fin d → Fin m => L ≤ digitBoxRadiusSq v ∧ digitBoxRadiusSq v ≤ U).card ≤
      (shellBand d m L U).card := by
  let enc : (Fin d → Fin m) ↪ (Fin d → ℕ) :=
    ⟨fun v i => (v i).val, fun x y h => funext fun i => Fin.ext (congrFun h i)⟩
  rw [← card_map (f := enc)]
  apply card_le_card
  intro x hx
  obtain ⟨x,hmem,rfl⟩ := mem_map.mp hx
  have hbounds : L ≤ digitBoxRadiusSq x ∧ digitBoxRadiusSq x ≤ U := (mem_filter.mp hmem).2
  exact mem_filter.mpr ⟨Behrend.mem_box.mpr (fun i => (x i).isLt), hbounds⟩


/-- At least half the digit box lies in an interval of 2H+1 squared norm levels
whenever H² is at least twice the variance bound d(m−1)^4. -/
theorem exists_half_shellBand (d m H : ℕ) (hm : 0 < m) (hH : 0 < H)
    (hwidth : 2*d*(m-1)^4 ≤ H^2) :
    ∃ L, m^d ≤ 2*(shellBand d m L (L+2*H)).card := by
  let c := (d:ℤ) * ∑ j : Fin m, (j.val : ℤ)^2
  have hv := box_centered_sum_le d m
  have hw : 2*(d:ℤ)*((m-1:ℕ):ℤ)^4 ≤ (H:ℤ)^2 := by exact_mod_cast hwidth
  have factor : 0 ≤ (m:ℤ)^d * (m:ℤ)^2 := by positivity
  have hvar : 2*(∑ x : Fin d → Fin m, ((m:ℤ)*digitBoxRadiusSq x-c)^2) ≤
      (Fintype.card (Fin d → Fin m) : ℤ) * ((m:ℤ)*H)^2 := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    dsimp [c]
    calc
      _ ≤ 2*((m:ℤ)^d*d*(m:ℤ)^2*((m-1:ℕ):ℤ)^4) := by linarith only [hv]
      _ = ((m:ℤ)^d*(m:ℤ)^2)*(2*d*((m-1:ℕ):ℤ)^4) := by ring
      _ ≤ _ := by simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_left hw factor
  obtain ⟨L,hL⟩ := half_in_band (@digitBoxRadiusSq d m) m H c hm hH hvar
  simp only [Fintype.card_fun,Fintype.card_fin] at hL
  exact ⟨L,hL.trans (Nat.mul_le_mul_left _ (card_band_le_shellBand d m L _))⟩

/-- Centered averaging replaces the full d(m−1)² range by 2H+1 levels,
while keeping at least half the points. -/
theorem rankin_concentrated_shell (d m H R : ℕ) (hm : 0 < m) (hH : 0 < H)
    (hw : 2*d*(m-1)^4 ≤ H^2) {A : Finset ℕ} (hA : QuadFree5 (A : Set ℕ))
    (hR : ∀ a ∈ A, a ≤ R) :
    m^d * A.card ≤ 2*(2*H+R+1)*Set.IsAPOfLengthFree.maxCard 5 (shellWidth d m) := by
  obtain ⟨L,hL⟩ := exists_half_shellBand d m H hm hH hw
  have hb := rankin_shell_band_bound d m L (L+2*H) R hA hR
  rw [Nat.add_sub_cancel_left] at hb
  calc
    _ ≤ (2*(shellBand d m L (L+2*H)).card)*A.card := Nat.mul_le_mul_right _ hL
    _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hb

end Erdos142Work
