import Erdos142Work.Extremal

/-! Finite upper bounds from restricting progression-free sets to arithmetic copies of intervals. -/
namespace Erdos142Work

open Finset
local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Restricting a progression-free set to an affine copy of an interval and
reading off the indices preserves progression-freeness. -/
theorem card_affine_window_le {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (hA : Free k A)
    (a d m : ℕ) (hd : 0 < d) :
    ((range m).filter fun i => a+d*i ∈ A).card ≤ r k m := by
  apply card_le_maxCard_range hk (filter_subset _ _)
  intro f b hf hdiff
  have hz := hA (fun i => a+d*f i) ((d:ℤ)*b) (fun i hi => (mem_filter.mp (hf i hi)).2) (by
    intro i hi
    push_cast
    linear_combination (d:ℤ) * hdiff i hi)
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hd.ne')

private theorem window_mass {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} (hA : Free k A)
    (a d m : ℕ) (hd : 0 < d) :
    (∑ i ∈ range m, if a+d*i ∈ A then 1 else 0) ≤ r k m := by
  simpa using card_affine_window_le hk hA a d m hd

private theorem total_mass {A : Finset ℕ} {n : ℕ} (h : A ⊆ range n) :
    (∑ i ∈ range n, if i ∈ A then 1 else 0) = A.card := by
  simp [inter_eq_right.mpr h]

/-- Splitting an interval into two consecutive intervals yields subadditivity. -/
theorem maxCard_subadd (k n m : ℕ) (hk : 2 ≤ k) : r k (n+m) ≤ r k n + r k m := by
  obtain ⟨A,hA,hf,he⟩ := exists_maxCard_range hk (n+m)
  rw [← he, ← total_mass hA, sum_range_add]
  apply Nat.add_le_add
  · simpa using window_mass hk hf 0 1 n (by decide)
  · simpa using window_mass hk hf n 1 m (by decide)

/-- The normalized extremal density cannot increase on passing to an integer multiple. -/
theorem maxCard_mul_scale (k b N : ℕ) (hk : 2 ≤ k) : r k (b*N) ≤ b*r k N := by
  induction b with
  | zero =>
    obtain ⟨A,hA,_,hc⟩ := exists_maxCard_range hk 0
    have hempty : A = ∅ := by simpa using hA
    simp [← hc, hempty]
  | succ b ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_subadd k (b*N) N hk).trans (Nat.add_le_add_right ih _)

private theorem sum_reflected_bounds (l c v : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < l, v ≤ f i + c + f (l-1-i)) :
    l*v ≤ 2*(∑ i ∈ range l, f i) + l*c := by
  have hs := sum_le_sum (s := range l) (f := fun _ => v)
    (g := fun i => f i + c + f (l-1-i)) (fun i hi => h i (mem_range.mp hi))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, sum_range_reflect] at hs
  omega

/-- Averaging the m ways to partition an interval into length-m blocks counts
every shorter boundary length twice, with its own extremal cardinality. -/
theorem maxCard_sliding_average (k N m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hmN : m ≤ N) :
    m*r k N ≤ (N-m+1)*r k m + 2*(∑ i ∈ range m, r k i) := by
  let q := (N-m)/m
  let s := (N-m)%m
  let v := m-(s+1)
  have hs : s < m := Nat.mod_lt _ hm
  have parts : s+1+v = m := by dsimp [v]; omega
  have div : N-m = s+m*q := (Nat.mod_add_div (N-m) m).symm
  rw [Nat.mul_comm m q] at div
  have cover : N = (q+1)*m+s := by rw [Nat.add_mul, one_mul]; omega
  have cut (j a b : ℕ) (hj : N = a+j*m+b) :
      r k N ≤ r k a + j*r k m + r k b := by
    rw [hj]
    exact (maxCard_subadd k (a+j*m) b hk).trans (Nat.add_le_add_right
      ((maxCard_subadd k a (j*m) hk).trans (Nat.add_le_add_left (maxCard_mul_scale k j m hk) _)) _)
  have left := sum_reflected_bounds (s+1) ((q+1)*r k m) (r k N) (r k) (by
    intro i hi
    apply cut (q+1)
    omega)
  have right := sum_reflected_bounds v (q*r k m) (r k N) (fun i => r k (s+1+i)) (by
    intro i hi
    apply cut q
    omega)
  have total : (s+1)*(q+1)+v*q = N-m+1 := by
    calc
      _ = (s+1+v)*q + (s+1) := by ring
      _ = _ := by rw [parts, Nat.mul_comm m q]; omega
  calc
    m*r k N = (s+1)*r k N + v*r k N := by rw [← Nat.add_mul, parts]
    _ ≤ _ := Nat.add_le_add left right
    _ = ((s+1)*(q+1)+v*q)*r k m +
        2*((∑ i ∈ range (s+1), r k i)+(∑ i ∈ range v, r k (s+1+i))) := by ring
    _ = _ := by rw [total, ← sum_range_add, parts]

end Erdos142Work
