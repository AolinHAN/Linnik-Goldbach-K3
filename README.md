# Two primes and three powers of two

This repository contains the Lean 4 formalization and numerical verification
scripts accompanying the paper *[Two primes and three powers of two](https://hexagonmath.org/2612.06076v2)*.

- [Statement.lean](Statement.lean) states the main result (`Paper.TheoremOne`) using only Mathlib.
- [LinnikGoldbach.lean](LinnikGoldbach.lean) proves it as `Paper.theorem_one`.
- [Audit.lean](Audit.lean) verifies the theorem signature, proof dependencies, and axiom footprint.

Here `Paper.GRH` denotes the generalized Riemann hypothesis for Dirichlet
$L$-functions (equation (1.5) of the paper, stated for every Dirichlet
character of positive modulus, including imprimitive characters and modulus
one) and enters as an explicit hypothesis of `Paper.TheoremOne`.

Let $r_{3}^{\ast}(N)$ count the ordered five-tuples $(p,q,i,j,k)$ satisfying
$N=p+q+2^i+2^j+2^k$, where $p,q$ are distinct odd primes in
$(N/(\log N)^{10},N]$ and $i,j,k$ are distinct integers in $[1,L]$ with
$L=\lfloor\log_2(N/(\log N)^{20})\rfloor$. Assuming `Paper.GRH`, there exist
a real constant $C>0$ and an integer $N_0\ge 1$ such that for every even
integer $N\ge N_0$,

```math
r_{3}^{\ast}(N) \gt 10^{-6}\frac{NL^3}{(\log N)^2},\qquad
10^{-6}N\log N \lt r_{3}^{\ast}(N) \le CN\log N.
```

## Build and verification

With [Elan](https://github.com/leanprover/elan) and Git installed, run the
following commands from this directory:

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false Audit.lean
```

These commands download the pinned Mathlib cache, build the formalization
under Lean `v4.36.0` (pinned in [lean-toolchain](lean-toolchain)), and execute
[Audit.lean](Audit.lean). The audit prints the main declarations, checks the
conditional type `Paper.GRH → Paper.Bounds`, walks the dependency graph, and
verifies that `Paper.theorem_one` depends only on the standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`), with no external GRH proof
or upstream three-power existence module in the import graph.

**Build time and parallelism.** All finite numerical certificates are checked
inside the Lean kernel, so a full cold build can take several hours. The
kernel checks are split into 35 independent Lake modules (covering
multiplicative orders, Chebyshev masks, exponential moments, simplex
cubature, density profiles, and the 21 strata of the inverse local mean) that
compile in parallel once their prerequisites finish. Lake selects parallelism
automatically:

- Set `LEAN_NUM_THREADS=<N>` in the environment to cap worker threads per Lean process (recommended on shared servers or machines with $\le 16\,\text{GB}$ RAM, since heavy `decide +kernel` jobs can run concurrently).
- Pass `+LinnikGoldbach:olean` to `lake build` (`lake build +LinnikGoldbach:olean`) if you want elaboration and kernel verification only, skipping C code generation.
- Retain `.lake/` to reuse build artifacts across incremental runs.

## Proof guide

Intermediate declarations live in the `K3` namespace, with the 104 sifting
levels indexed from `0` to `103`.

| Paper | Formal proof |
| --- | --- |
| §1 | [Ordered tuples](K3/Counting/Tuples.lean) gives the bijection with the convolution count and the 12 orderings. |
| §§2–3 | [Moments](K3/Moments.lean) and [correlations](K3/Correlations) give `proposition_one`. |
| §§4–5 | [Prime sums](K3/PrimeSums) and [large values](K3/LargeValues) give `step_bound` and `majorants`. |
| §§6–7 | [Divisor sums](K3/Transfer) and [sifted integers](K3/Sifted) give `replacement` and `restricted_bound`. |
| §8 | [Layer sums](K3/Data/LayerSums.lean) give `raw_count` via the moment bounds. [Counting](K3/Counting) removes repetitions and proves the upper bound. |
| Appendix A | [Distribution](K3/Distribution), the [linear sieve](K3/Sieve) and [prime pairs](K3/PrimePairs) give `base_pairs` with factor $3.415$. |
| Appendices B–D | [Local factors](K3/LocalFactors), [cubature](K3/Quadrature) and [integer tables](K3/Data) supply the numerical bounds. |

### Lemmas and propositions

Declaration names below are relative to `K3`. Both general statements (for
arbitrary shifts, weights, or boxes) and the specializations entering
`Paper.theorem_one` are formalized.

| Paper | Entry point | Meaning |
| --- | --- | --- |
| Lemma 1 | [`lemma_one`](LinnikGoldbach.lean) | The inverse mean and the variance on every fiber in (2.7). [LocalMoments](K3/Article/LocalMoments.lean) uses the normalized indicator of one class. |
| Lemma 2 | [`lemma_two`](K3/Article/OrderTail.lean) | Summability and the uniform two-exponent tail, with zero contribution at shift zero. |
| Lemma 3 | [`lemma_three`](K3/Article/LemmaThree.lean) | Both signs, reflections, three mixed products, the diagonal with coefficient $1/2+0.001$, and vanishing in nonreduced classes. |
| Lemma 4 | [`lemma_four`](LinnikGoldbach.lean) | Every fixed primorial and the full nonzero shift range. The smaller index labels the class. The bound $3.415$ absorbs the vanishing error for large $N$. |
| Lemmas 5 and 6 | [`lemma_five` and `lemma_six`](K3/Article/PrimeSums.lean) | The powers in (4.2) and (4.8), including every rational translate. |
| Lemma 7 | [`SectionWeight.lemma_seven`](K3/SectionWeights/LemmaSeven.lean) | General symmetric step weights. The [profile](K3/SectionWeights/Profile.lean) admits strict and weak partial-sum cuts. The [continuous sieve bound](K3/SectionWeights/Sieve.lean) includes $e^{-\gamma}$. |
| Lemma 8 | [`lemma_eight`](LinnikGoldbach.lean) | Unweighted prime counts under (A.1)–(A.3), with the supremum over complex sequences. |
| Lemma 9 | [`lemma_nine`](LinnikGoldbach.lean) | [Rectangular boxes](K3/Article/LemmaNine.lean) with the main term $X_{\mathcal B}$ of (A.14). The [cube specialization](K3/Article/Cubes.lean) enters the proof of Lemma 4. |
| Propositions 1–4 | [`proposition_one`, `restricted_bound`, `majorants`, `replacement`](LinnikGoldbach.lean) | The global and restricted mean squares, the level-set majorants and the divisor-sum comparison. [Translations](K3/Article/Translations.lean) gives the translated bounds in Proposition 3. |

In §7 the arithmetic weights sum over prime factors with multiplicity;
[Arithmetic](K3/SectionWeights/Arithmetic.lean) establishes agreement with the
ordered construction on squarefree integers, and
[Exceptions](K3/SectionWeights/Exceptions.lean) bounds non-squarefree
contributions. Nonzero shifts of either sign are handled uniformly by
exchanging the factors at the smaller and larger binary exponents. The level
$y=122/800$ corresponds to row `31`.

### The variable residue in Appendix A

For Appendix A, blockwise dispersion estimates for a moving signed residue are
adapted from the `Lichtman2023MovingResidueTwf153over256` library (cited as
`[MR]` in the paper; see [vendor/README.md](vendor/README.md) for pinned
upstream revisions and local changes). The trilinear factorization criterion,
fixed-class variance comparison, completion modulo $dQ$, and passage to prime
counts are formalized in [K3/Distribution](K3/Distribution):

| Paper | Lean |
| --- | --- |
| (A.1)–(A.3) | [TrilinearNorm](K3/Distribution/TrilinearNorm.lean) identifies the supremum with the upper-bound test. [ModulusSupport](K3/Distribution/ModulusSupport.lean) gives the effective level $N^{0.5979}$. |
| (A.4) | [DistributionStatement](K3/Distribution/DistributionStatement.lean) expresses the estimate in terms of prime counts and $\Sigma(N)$. The theorem is `K3.Pair.Factors.prime_distribution` in [PrimeDistribution](K3/Distribution/PrimeDistribution.lean). |
| (A.5)–(A.6) | [MovingEstimate](K3/Distribution/MovingEstimate.lean) states `moving_residue` for a growing class modulus. It and the prime estimate share [RowBounds](K3/Distribution/RowBounds.lean) and [SeparatedRows](K3/Distribution/SeparatedRows.lean). |
| Zero term | [ResidueVariance](K3/Distribution/ResidueVariance.lean) compares the variance on one class to that modulo $qQ$. [FixedProgression](K3/Distribution/FixedProgression.lean) applies the comparison. |
| (A.7)–(A.8) | [ProductCutoff](K3/Distribution/ProductCutoff.lean) separates the sharp cutoff. [ModulusDistribution](K3/Distribution/ModulusDistribution.lean) applies the norm test at the length of the short factor. |
| (A.9)–(A.12) | [JointModulus](K3/Distribution/JointModulus.lean) and [LongProgressions](K3/Distribution/LongProgressions.lean) treat the long variables modulo $dQ$. [PrimeEstimate](K3/Distribution/PrimeEstimate.lean) and [PrimeRemainder](K3/Distribution/PrimeRemainder.lean) remove higher powers and the remaining progression errors. |

## Numerical reproduction

To regenerate and cross-check the standalone numerical certificates (requiring
Python 3.9+ and a C++20 compiler with signed 128-bit integer support), run:

```sh
python3 -B cert/run.py --sanitize
python3 -B cert/data.py
```

The first script recomputes all five certificate outputs from
[cert/masks.txt](cert/masks.txt) and [cert/scores.txt](cert/scores.txt) in a
clean temporary directory and verifies byte-for-byte agreement with
[cert/results](cert/results). The second script checks consistency against the
seven Lean data modules under [K3/Data](K3/Data) (and, when the TeX source is
present in `../Paper/` or passed via `--paper PATH`, verifies Table 1 and
equations (8.2)–(8.3)). The Lean kernel verifies all integer witnesses
independently of these external scripts.

Optional flags and environment variables for the scripts:

- `CXX=<compiler>`: select the C++20 compiler used by `cert/run.py` (default: `c++`, compiled with `-O3 -std=c++20`).
- `--sanitize` (`cert/run.py`): enable `-fsanitize=undefined -fno-sanitize-recover=all` under Clang/GCC to trap any signed overflow.
- `--save DIR` (`cert/run.py`): save a copy of the regenerated outputs to `DIR`.
- `--paper PATH` (`cert/data.py`): verify Table 1 and (8.2)–(8.3) against the TeX file at `PATH`.
- `--write` (`cert/data.py`): rewrite the generated integer data blocks in `K3/Data/*.lean`.

## Upstream sources and licenses

Pinned upstream revisions, local adaptations, and license notices for the
vendored modules under [vendor/](vendor) are documented in
[vendor/README.md](vendor/README.md).
