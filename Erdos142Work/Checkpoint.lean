import Erdos142Work.Bounds
import Erdos142Work.RankinFive
import Erdos142Work.ShellExample

/-!
# Erdős 142 research checkpoint

The problem asks for an asymptotic equivalent of the largest size of a subset
of {1, …, N} avoiding a nonconstant k-term arithmetic progression. The results
here are lower bounds for the exact function in formal-conjectures.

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

`Erdos142Work.rankin_lower_bound` in `RankinFive.lean` gives the following
inequality for every N ≥ 2 and k ≥ 5.

    N * exp(−26 * (ln N)^(1/3)) ≤ r_k(N).

The integer version, `rankin_five_all`, bounds the density loss by a factor
of 2^(26 floor(cuberoot(floor(log₂ N)))). The explicit constant comes from
the estimates in `RankinScales.lean`. This formalizes the classical Rankin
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

A next step toward sharper estimates is to bound the variance of the squared
norm in the digit box. A concentration estimate would locate many points in a
shorter interval of squared radii for the averaging argument.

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
for name in ProgressionProduct Extremal PrimeDigits Bounds QuadraticSphere ShellCount QuadraticSeed RankinShell ShellExample RankinRecurrence RankinScales RankinFive; do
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
