import Erdos142Work.Bounds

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

The asymptotic formula remains open. O'Bryant's published lower bounds are
stronger for sufficiently large N. A concrete next milestone toward the
higher-dimensional construction for k = 5 is to formalize how squared norms
of vector-valued quadratic progressions give scalar polynomial progressions
of degree at most four. The nonzero leading coefficient and the count of
available norm levels are separate parts of that argument.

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
for name in ProgressionProduct Extremal PrimeDigits Bounds; do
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
