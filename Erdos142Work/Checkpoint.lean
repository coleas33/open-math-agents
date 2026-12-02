import Erdos142Work.Bounds
import Erdos142Work.RankinFive
import Erdos142Work.ShellExample
import Erdos142Work.ConcentratedRecurrence
import Erdos142Work.Doubling
import Erdos142Work.RothEnergy
import Erdos142Work.ScaleWindows

/-!
# Erdős 142 research checkpoint

The problem asks for an asymptotic equivalent of the largest size of a subset
of {1, …, N} avoiding a nonconstant k-term arithmetic progression. The results
here bound that exact function and compare it across interval lengths.

* `ProgressionProduct.lean` proves that ordinary progression-free digit sets
  multiply at radix 2m−1. It handles signed differences inside each digit.
* `Extremal.lean` moves between zero-based digit sets and the one-based
  extremal problem. Its product bound can be iterated for every k ≥ 2.
* `PrimeDigits.lean` proves a modular version that works whenever the allowed
  low digits exclude every progression with nonzero step in the residue ring.
  In prime radix p ≤ k, omitting one residue suffices.
* `Bounds.lean` lifts a finite modular certificate to all digit lengths. The
  residues {0,1,2,4,5,7} modulo 11 give 6^t integers with no four-term
  progression. At t = 3, translating the integers by one places them in
  [1,932]. The prime-5 construction gives 64 integers in [1,94] avoiding a
  five-term progression.

## Five-term lower bound

`Erdos142Work.rankin_lower_bound_refined` in `RankinFive.lean` gives the following
inequality for every N ≥ 2 and k ≥ 5.

    N * exp(−(19/2) * (ln N)^(1/3)) ≤ r_k(N).

The integer version, `rankin_five_all_refined`, bounds the density loss by a factor
of 2^(12 floor(cuberoot(floor(log₂ N)))). `AdaptiveScales.lean` chooses a larger
inner digit box to control the ratio between its encoded range and the size of the
outer box. `SmallScale.lean` covers the first three cubic logarithmic scales with
ternary digits. `AdaptiveReal.lean` converts the result to natural logarithms.
The previous proof gave the constant 26. This formalizes the classical Rankin
lower-bound rate for five terms. O'Bryant's published result gives a sharper
estimate. The asymptotic equivalent requested in problem 142 remains open.

The proof starts with `QuadraticSphere.lean`. The fourth difference of the five
squared norms is six times the squared norm of the vector second difference.
A constant squared norm therefore forces a quadratic progression to be constant.
`QuadraticSeed.lean` encodes a lattice sphere in radix 4p−3. Its integers supply
quadratic-free squared radii for a second box. In `RankinShell.lean`, using
these radii gives a union of spheres whose radix-2m−1 encoding avoids five-term
arithmetic progressions. `ShellCount.lean` counts the points over all translations
of the selected radii. `RankinRecurrence.lean` combines the two counts before
the parameter choices in `RankinScales.lean` and `RankinFive.lean`.

One finite example in `ShellExample.lean` selects 31 points in a 5×5×5 box
using squared norms 10, 12, 14, 17, 19 and 21. Lean checks the radius set and
the point count directly.

## Concentration of squared radii

`BoxVariance.lean` calculates the exact second central moment of the squared
radius for uniformly sampled digits. `Concentration.lean` deduces that at least
half the box lies in 2H+1 consecutive squared-norm levels whenever
H² ≥ 2d(m−1)⁴, for positive H and m. The full box has d(m−1)²+1 possible
integer levels in its bounding interval. `ShellBand.lean` applies the shorter
interval to the five-term shell-counting argument.
`ConcentratedRecurrence.lean` allows each of the two boxes to use the smaller
of its full-range and concentrated counting factors.

For example, in a four-dimensional box with five digits per coordinate, 478 of
625 points have squared norm from 9 through 36. For the six radii used in
`ShellExample.lean`, averaging over this band proves r₅(3281) ≥ 74. Averaging
over the full range with the same parameters gives 50. These are bounds from
this particular construction. The improvement to the all-interval constant
above comes from the digit-box parameters and the logarithm estimate.

The next quantitative step is to optimize the box dimensions together with
the concentrated sphere counts and track the factors that grow as powers of
log N. O'Bryant's published estimate provides a comparison at that precision.

## Growth between scales

For every k ≥ 5, doubling the interval multiplies its extremal size by at
least 3/2 and at most 2. For every k ≥ 3 and fixed integer b ≥ 2, the
fraction of j < J with r_k(b^(j+1)) ≤ b exp(−ε) r_k(b^j) tends to zero
for each ε > 0. For k ≥ 5 the number of these indices is at most
(19/(2ε)) (J ln b)^(1/3). The window estimate counts overlapping blocks of
h dilations. The argument telescopes the logarithm of the density and does
not control which indices are exceptional. The related regular-scales
reduction by thomasfredrickson is discussed in
https://github.com/lefttosolve2/open-math-agents/issues/16019 .

Problem statement:
https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean

Lower-bound construction:
https://arxiv.org/abs/0811.3057

## Verification

Use Lean 4.33.1 and the formal-conjectures revision linked above with its
pinned mathlib. From the prepared formal-conjectures checkout, set WORK to
the absolute path of the directory containing Erdos142Work and run:

```sh
export LEAN_PATH="$WORK${LEAN_PATH:+:$LEAN_PATH}"
for name in ProgressionProduct Extremal PrimeDigits Bounds QuadraticSphere ShellCount QuadraticSeed RankinShell RankinRecurrence RankinScales ShellBand BoxVariance Concentration ShellExample ConcentratedRecurrence AdaptiveScales SmallScale AdaptiveReal RankinFive UpperTransfer BehrendTransfer Doubling RothEnergy ScaleInterpolation ScaleLoss ScaleWindows; do
  lake env lean -R "$WORK" -o "$WORK/Erdos142Work/$name.olean" "$WORK/Erdos142Work/$name.lean" || exit 1
done
lake env lean -R "$WORK" "$WORK/Erdos142Work/Checkpoint.lean"
```
-/

#print axioms Erdos142Work.maxCard_mul_le
#print axioms Erdos142Work.maxCard_pow_le
#print axioms Erdos142Work.cyclic_powers
#print axioms Erdos142Work.prime_powers
#print axioms Erdos142Work.four_powers
#print axioms Erdos142Work.two_hundred_sixteen_le_r4
#print axioms Erdos142Work.sixty_four_le_r5
#print axioms Erdos142Work.fourth_diff_normSq
#print axioms Erdos142Work.quadFree5_sphere
#print axioms Erdos142Work.exists_large_digitBoxShell
#print axioms Erdos142Work.rankin_two_stage
#print axioms Erdos142Work.sixLevelShell_le_r5
#print axioms Erdos142Work.rankin_five_all
#print axioms Erdos142Work.rankin_lower_bound
#print axioms Erdos142Work.box_centered_sum_eq
#print axioms Erdos142Work.exists_half_shellBand
#print axioms Erdos142Work.rankin_concentrated_shell
#print axioms Erdos142Work.rankin_concentrated_two_stage
#print axioms Erdos142Work.sixLevelBand_le_r5
#print axioms Erdos142Work.rankin_five_all_refined
#print axioms Erdos142Work.rankin_lower_bound_refined
#print axioms Erdos142Work.maxCard_sliding_average
#print axioms Erdos142Work.maxCard_three_eq_rothNumberNat
#print axioms Erdos142Work.three_mul_le_two_mul_doubling
#print axioms Erdos142Work.threeAPFree_off_diagonal_energy
#print axioms Erdos142Work.density_dilations_on_plateau
#print axioms Erdos142Work.exceptionalScales_density_zero
#print axioms Erdos142Work.windowLoss_eq
#print axioms Erdos142Work.exceptionalWindows_bound
