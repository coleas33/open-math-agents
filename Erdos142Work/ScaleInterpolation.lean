import Erdos142Work.UpperTransfer
import Erdos142Work.RankinRecurrence

/-! Comparing extremal densities at intermediate integer lengths by partitioning intervals. -/
namespace Erdos142Work
local notation "r" => Set.IsAPOfLengthFree.maxCard

/-- Proportion of a length-N interval occupied by a largest progression-free set. -/
noncomputable def extremalDensity (k N : ℕ) : ℝ := (r k N : ℝ) / N

private theorem count_le_blocks {k A : ℕ} (hk : 2 ≤ k) (hA : 0 < A) (N : ℕ) :
    r k N * A ≤ (N + A) * r k A := by
  have hcover : N ≤ (N/A + 1)*A := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N/A) A]
    have := Nat.mod_add_div N A
    have := Nat.mod_lt N hA
    omega
  have h := (maxCard_mono_interval hk hcover).trans (maxCard_mul_scale k (N/A+1) A hk)
  calc
    r k N * A ≤ ((N/A+1)*r k A)*A := Nat.mul_le_mul_right _ h
    _ = ((N/A)*A+A)*r k A := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self N A) A)

private theorem real_count_le_blocks {k A : ℕ} (hk : 2 ≤ k) (hA : 0 < A) (N : ℕ) :
    (r k N : ℝ) ≤ ((N : ℝ) + A) * extremalDensity k A := by
  rw [extremalDensity, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hA)]
  exact_mod_cast count_le_blocks hk hA N

private theorem count_eq_density {k N : ℕ} (hN : 0 < N) :
    (r k N : ℝ) = (N : ℝ) * extremalDensity k N := by
  unfold extremalDensity
  field_simp

/-- Rounding a length N up to a multiple of A costs at most A/N in relative density. -/
theorem extremalDensity_le_rounded {k A N : ℕ} (hk : 2 ≤ k) (hA : 0 < A) (hN : 0 < N) :
    extremalDensity k N ≤ extremalDensity k A * (1 + (A:ℝ)/N) := by
  change (r k N : ℝ)/N ≤ _
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  calc
    _ ≤ ((N:ℝ)+A) * extremalDensity k A := real_count_le_blocks hk hA N
    _ = _ := by field_simp

/-- At every intermediate length both endpoint comparisons are valid simultaneously. -/
theorem density_endpoint_interpolation {k A N B : ℕ} (hk : 2 ≤ k) (hA : 0 < A)
    (hAN : A ≤ N) (hNB : N ≤ B) :
    extremalDensity k N ≤ extremalDensity k A * (1+(A:ℝ)/N) ∧
    extremalDensity k B ≤ extremalDensity k N * (1+(N:ℝ)/B) := by
  exact ⟨extremalDensity_le_rounded hk hA (by omega),
    extremalDensity_le_rounded hk (by omega) (by omega)⟩

/-- If a long interval retains most of the density at scale A, every intermediate
length inherits a lower bound. Bounding the remainder separately at scale A
makes this estimate uniform all the way up to B. -/
theorem density_from_endpoints {k A N B : ℕ} (hk : 2 ≤ k) (hA : 0 < A)
    (hAN : A ≤ N) (hNB : N ≤ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgood : (1-δ) * extremalDensity k A ≤ extremalDensity k B) :
    (1-2*δ-2*(A:ℝ)/B)*extremalDensity k A ≤ extremalDensity k N := by
  let q := B/N
  let s := B%N
  have hn : 0 < N := by omega
  have hb : 0 < B := by omega
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hNB)
  have hs : s < N := Nat.mod_lt _ hn
  have hparts : q*N+s = B := by
    change B/N*N+B%N = B
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have half_nat : B ≤ 2*(q*N) := by
    have hr : N ≤ q*N := by simpa using Nat.mul_le_mul_right N hq
    omega
  have half : (B:ℝ) ≤ 2*((q:ℝ)*N) := by exact_mod_cast half_nat
  have parts : (q:ℝ)*N + s = B := by exact_mod_cast hparts
  have split : r k B ≤ q * r k N + r k s := by
    rw [← hparts]
    exact (maxCard_subadd k (q*N) s hk).trans (Nat.add_le_add_right (maxCard_mul_scale k q N hk) (r k s))
  have split' : (r k B : ℝ) ≤ (q:ℝ)*(r k N : ℝ) + r k s := by exact_mod_cast split
  rw [count_eq_density hb, count_eq_density hn] at split'
  have rem := real_count_le_blocks hk hA s
  have endpoint := mul_le_mul_of_nonneg_left hgood hb'.le
  have diff : (q:ℝ)*N*(extremalDensity k A - extremalDensity k N) ≤
      (δ*B+A) * extremalDensity k A := by
    nlinarith only [split', rem, endpoint, congrArg (fun z : ℝ => z * extremalDensity k A) parts]
  have hρ : 0 ≤ extremalDensity k A := by unfold extremalDensity; positivity
  have cost : 0 ≤ (2*δ+2*(A:ℝ)/B)*extremalDensity k A := by positivity
  by_cases hsign : 0 ≤ extremalDensity k A - extremalDensity k N
  · have twice := mul_le_mul_of_nonneg_right half hsign
    have error : extremalDensity k A - extremalDensity k N ≤
        (2*δ+2*(A:ℝ)/B)*extremalDensity k A := by
      calc
        _ ≤ 2*((δ*B+A)*extremalDensity k A)/B := by
          apply (le_div_iff₀ hb').mpr
          nlinarith only [twice, diff]
        _ = _ := by field_simp
    linarith
  · linarith

/-- One pair of high-density endpoints stabilizes every integer dilation bN
inside the same interval, with an error independent of b. -/
theorem density_dilations_on_plateau {k A N B : ℕ} (hk : 2 ≤ k) (hA : 0 < A)
    (hAN : A ≤ N) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hbuffer : (A:ℝ) ≤ ε*N)
    (hgood : (1-δ)*extremalDensity k A ≤ extremalDensity k B)
    (b : ℕ) (hb : 0 < b) (hwindow : b*N ≤ B) :
    (1-2*δ-3*ε)*extremalDensity k N ≤ extremalDensity k (b*N) ∧
    extremalDensity k (b*N) ≤ extremalDensity k N := by
  have hn : 0 < N := by omega
  have hNmul : N ≤ b*N := by simpa using Nat.mul_le_mul_right N hb
  have hNB := hNmul.trans hwindow
  have hbN : 0 < b*N := by positivity
  have hBp : 0 < B := by omega
  have hρA : 0 ≤ extremalDensity k A := by unfold extremalDensity; positivity
  have hρN : 0 ≤ extremalDensity k N := by unfold extremalDensity; positivity
  have hρbN : 0 ≤ extremalDensity k (b*N) := by unfold extremalDensity; positivity
  have eN : (A : ℝ)/N ≤ ε := (div_le_iff₀ (by exact_mod_cast hn)).mpr hbuffer
  have eB : (A : ℝ)/B ≤ ε := (div_le_iff₀ (by exact_mod_cast hBp)).mpr
    (hbuffer.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNB) hε))
  have upper : extremalDensity k N ≤ (1+ε)*extremalDensity k A := by
    rw [mul_comm]
    exact (extremalDensity_le_rounded hk hA hn).trans
      (mul_le_mul_of_nonneg_left (by linarith) hρA)
  have lower := density_from_endpoints hk hA (hAN.trans hNmul) hwindow hδ hgood
  constructor
  · by_cases hcoef : 0 ≤ 1-2*δ-3*ε
    · calc
        _ ≤ (1-2*δ-3*ε)*(1+ε)*extremalDensity k A := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left upper hcoef
        _ ≤ (1-2*δ-2*(A:ℝ)/B)*extremalDensity k A := by
          apply mul_le_mul_of_nonneg_right _ hρA
          have z := mul_le_mul_of_nonneg_right (show 1-2*δ-3*ε ≤ 1 by linarith) hε
          rw [mul_div_assoc]
          linarith only [z, eB]
        _ ≤ _ := lower
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hρN).trans hρbN
  · have h := maxCard_mul_scale k b N hk
    have up : (r k (b*N) : ℝ) ≤ (b:ℝ) * (r k N : ℝ) := by exact_mod_cast h
    rw [count_eq_density hbN, count_eq_density hn, Nat.cast_mul] at up
    have hpos : 0 < (b:ℝ)*N := by positivity
    exact (le_of_mul_le_mul_left (by simpa only [mul_assoc] using up) hpos)

end Erdos142Work
