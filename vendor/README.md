# Sources and local changes

Lean is pinned in [lean-toolchain](../lean-toolchain). Lake fetches
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and its transitive dependencies at the revisions in
[lake-manifest.json](../lake-manifest.json).

## Analytic inputs for prime sums and dispersion

The 284 modules listed in [sources.tsv](sources.tsv) are based on the
following two sources under the [Apache License 2.0](LICENSE). The path
column is relative to the upstream `lean/` directory and to this local
`vendor/` directory.

* **GP** refers to [Three powers of two under GRH and Elliott–Halberstam](https://github.com/Goldbach-Proofs/linnik-goldbach-k3-grh-eh/tree/6188b52ac97b75ab0bcf78e3119d87aa7a3b7718/lean),
  revision `6188b52ac97b75ab0bcf78e3119d87aa7a3b7718`. Twelve files
  supply progression and variance estimates used under the hypothesis
  (1.5). The proof does not assume Elliott–Halberstam.
* **MR** refers to the [moving signed residue and triply well-factorable weights](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/a21b26dd6ded017cdea4f4f172d245b027b7108a/lean/Conjectures/Goldbach/Lichtman2023MovingResidueTwf153over256)
  project by the Goldbach Proofs contributors, contributed under
  `gfhdhytghd`, revision `a21b26dd6ded017cdea4f4f172d245b027b7108a`
  of 13 December 2026. The 272 files include its analytic dependencies.
  The three-power task [OC] is absent from that revision.
  `GmSmoothedExplicitFormula.lean` is used by the GP chain and matches
  the MR revision byte for byte. Its GP version differs only in line endings.

The last column of [sources.tsv](sources.tsv) identifies each file. The
original Git blob identifier records the exact upstream contents, including
line endings. For the 274 unmodified files the delivered bytes are also
covered by [upstream.sha256](upstream.sha256). For the ten adaptations,
[moving-residue.patch](moving-residue.patch) gives all changes from MR.
No external proof of GRH is included.

### Changes to the moving-residue modules

The following files are under
[Conjectures/Goldbach/Lichtman2023MovingResidueTwf153over256](Conjectures/Goldbach/Lichtman2023MovingResidueTwf153over256).
The original comments and further attributions are retained.

| Modules | Local changes |
| --- | --- |
| `MrDefs`, `MrCellDefs` | Add the fixed modulus and residue, separate unrestricted and restricted sums, and pass the coefficient assumptions through a predicate on the dyadic data. Retain the block estimates at level $H^{0.598}$ and lower short exponent $0.024$. |
| `MrAction` | Prove linearity before and after restricting the summation to a class. |
| `MrCenter` | Give the zero-term estimate with a variance premise only on the chosen outer moduli. |
| `MrMeshCore`, `MrMesh` | Apply the exceptional-set argument after restriction to the class. |
| `MrMediumRect`, `MrMedium` | Expose the short-interval variance estimate and carry the new predicate through the smooth and rough decomposition. |
| `MrLongCore` | Allow any reduced target at the rectangle step. The new argument sums over the joint modulus in [LongProgressions](../K3/Distribution/LongProgressions.lean). |
| `MrPrime` | Carry the predicate through the three cases of the cubic Heath-Brown identity. |

The factorization criterion of (A.3), the treatment of the fixed class
by variance and the Chinese remainder theorem, the separation of the
large-modulus cutoff, the assembly of the dispersion bound and the
return to prime counts are proved in [K3/Distribution](../K3/Distribution).
The top-level distribution theorem for triply well-factorable weights
is not used.

## Multiplicative orders and Ramanujan sums

The following material is adapted from Andrew D. Droll's [goldbach-frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/b9a1090c996159da138958e0939535a836e49d63/lean/Goldbach), revision `b9a1090c996159da138958e0939535a836e49d63`. See [Orders-LICENSE](Orders-LICENSE). The applicable lines of the upstream [NOTICE](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/NOTICE) follow.

```text
goldbach-frontier
Copyright 2026 the authors
```

| Local file | Source in the upstream Goldbach directory |
|---|---|
| `Conjectures/Orders/Definitions.lean` | `LinnikDefs.lean` |
| `Conjectures/Orders/Divisors.lean` | `LinnikConstantsAuxDivisors.lean` |
| `Conjectures/Orders/Estimates.lean` | `LinnikConstantsAuxEstimates.lean` |
| `Conjectures/Orders/Growth.lean` | `LinnikConstantsAuxGrowth.lean` |
| `Conjectures/Orders/Sum.lean` | `LinnikConstantsAuxSum.lean` |
| [FactorialWeights](../K3/FactorialWeights.lean) | The summation argument in `log_over_gap_le` from `LinnikConstantsAuxGrowth.lean` |
| [RationalArcs](../K3/PrimeSums/RationalArcs.lean) | The argument of `coprime_ram_sum` in `DigitsRamanujanAuxModel.lean` |

The order lemmas have been extracted into `K3.Orders`, with changes to imports and a generalization of the product bound. The finite sample is supplied by the present proof. The Ramanujan sum is expressed in the real divisor form used in Section 4.

## Linear sieve and Mertens' product

The ten files in `AnalyticNumberTheory/` come from [lixiang90/AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean/tree/ee0c5f6412e1e6b564f60fda355415ff90173ee3/AnalyticNumberTheory), revision `ee0c5f6412e1e6b564f60fda355415ff90173ee3`. See [Sieve-LICENSE](Sieve-LICENSE). Six files are unchanged. The proofs in `ExponentialIntegralReal` and `BuchstabNormalization` include compatibility changes made for Lean 4.35 and retained in 4.36. `Summation/Abel` has been shortened. `PrimeDistribution/Chebyshev` retains the part needed for Mertens' formula, with the logarithmic prime sum supplied by [FactorialWeights](../K3/FactorialWeights.lean).
