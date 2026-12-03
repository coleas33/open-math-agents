# A profile construction for three-term progression-free sets

Let $r_3(N)$ denote the largest size of a subset of $\{1,\ldots,N\}$ containing no nonconstant three-term arithmetic progression. The theorem `ProfileIntegerBound.leading_erdos_bound` gives the following inequality for every fixed $\varepsilon>0$ and all sufficiently large $N$.

```math
r_3(N) \ge N\,2^{-(C+\varepsilon)\sqrt{\log_2 N}},\qquad C=2\sqrt{\log_2(240/71)}.
```

The theorem `ProfileQuantitative.erdos_bound` gives an explicit bound for every integer $N\ge 1$, with natural logarithms. The Lean statement also includes $N=0$.

```math
r_3(N)\ \ge\ \frac{N\exp\!\big(-2\sqrt{\log(240/71)}\,\sqrt{\log N}\big)}{331776\,e\,(1+\sqrt{\log N})^3}.
```

The proof uses **caprest’s** planar profile and trimmed area estimate of $71/240-\delta/2$. The bridge translates the horizontal coordinate by $1/2$, preserves the area, and verifies the midpoint inequality required by **ReSparkOS’s** integer construction. Choosing a trim that depends on $N$ gives the explicit bound above. The asymptotic equivalent requested in Erdős #142 remains open. [caprest’s profile and area proof](https://github.com/caprest/open-math-agents/blob/362d5d3c2c52768670f5056302a713cd6bda7d5f/research/erdos142/ProfileBlock.lean) · [ReSparkOS’s integer transfer](https://github.com/ReSparkOS/open-math-agents/blob/ba7f968a302b85505d2679add730e9b2e77d5fcd/research/erdos-142/outputs/HeavyHeightSlice.lean) · [ReSparkOS’s radix optimization](https://github.com/ReSparkOS/open-math-agents/blob/ba7f968a302b85505d2679add730e9b2e77d5fcd/research/erdos-142/outputs/RadixBoundOptimization.lean)

The profile coefficient is approximately 2.65115. On November 30, 2026, Elsholtz and Roth reported a stronger asymptotic lower bound of the same form with coefficient below 2.60685. [Elsholtz and Roth, arXiv:2611.40206](https://arxiv.org/abs/2611.40206)

## Reproduce the Lean check

The verifier uses Python 3, Git, and Lake. The pinned formal-conjectures checkout uses Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Prepare the dependencies once in a separate directory. [Pinned formal-conjectures source](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic
```

From the research checkout containing this directory and `Erdos142Work/`, run

```sh
python research/erdos142-profile/verify.py /absolute/path/to/formal-conjectures
```

The script fetches the required Lean modules from both contributors at the revisions linked above. It checks each Git blob ID, builds the modules in a fresh temporary directory, and runs `#print axioms` on the finite, asymptotic and quantitative results. It checks that all reported axioms are among `propext`, `Classical.choice`, and `Quot.sound`.

For offline replay, pass `--upstream-sources /path/to/caprest/research/erdos142 /path/to/ReSparkOS/research/erdos-142/outputs` with both checkouts at the commits linked above. Preserve original line endings when preparing the source directories because the verifier checks Git blob IDs. If the bridge is stored separately from `Erdos142Work/`, add `--project /path/to/research-checkout`.
