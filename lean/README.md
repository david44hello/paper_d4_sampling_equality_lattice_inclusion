# Lean 4 Formalization: 4D Checkerboard Rigidity at the Unit Fourier Gap

Formalization of core theorems and technical lemmas across all seven parts of *Sufficient Lattice Density or Near-Maximal Projected Pair Counts Force 4D Checkerboard Rigidity at the Unit Fourier Gap* by Dave Goel ([doi:10.5281/zenodo.25780678](https://doi.org/10.5281/zenodo.25780678), version 1).

## Machine Checks Passed

All checks ran on Lean `v4.37.1` (Mathlib `v4.37.1`):

- `lake build D4Rigidity RegistryChallenge RegistrySolution PrintAxioms`: PASS (`5959` jobs, `0` errors, `0` warnings in `D4Rigidity`, `RegistrySolution`, and `PrintAxioms`).
- `lake env lean PrintAxioms.lean`: PASS (`75` declarations checked; every declaration uses only `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` custom axioms).
- `lake --no-cache comparator`: PASS (`66` theorems compared between `RegistryChallenge` and `RegistrySolution`; both Lean default kernel and `nanoda` kernel accept the solution).
- External kernel checks on all `75` exported declarations (`5,950,458` NDJSON lines):
  - `nanoda_bin 0.4.31` (bundled): PASS (`45,558` declarations checked, `0` typechecker errors).
  - `nanoda_bin 0.4.32` (standalone): PASS (`45,558` declarations checked, `0` typechecker errors).
  - `con-leche --verified`: PASS (`43,632` declarations accepted).
  - `con-ron --verified`: PASS (`43,632` declarations accepted).
- `LEAN_NUM_THREADS=1 lake env leanchecker D4Rigidity`: PASS (exit `0`).

## Scope and Honesty Statement

This is a **partial formalization** covering the finite-dimensional, algebraic, lattice-geometric, analytic-inequality, matrix-sampling, $\mathbb{F}_2^4$/$\mathbb{F}_3^2$-combinatorial, Hilbert–Schmidt rank-perturbation, and projected-pair-geometry components of all seven parts of version 1 of the paper (`4,850` lines across `D4Rigidity/*.lean`, `75` proved theorems, `66` compared in `comparator.json`).

**Not formalized in this release:**
- Tempered-distribution Fourier-gap formalism, Poisson summation for Schwartz weights, and vague-topology compactness / subsequence extraction for translation-bounded counting measures.
- Full approximate-patch limit transfers (Parts 1–6, Theorem 2 patch upgrades), shrinking-gap regular-ball stability, and conditional high-density Gaussian energy comparisons.
- External published companion theorems cited by the paper (the four-dimensional sphere-packing and separation bounds, supporting-grid theorems, and local sampling/diffraction precedents).

The comments in this library are short summaries and do not repeat every hypothesis. What is proved is the Lean statement in each declaration. See [WHAT_TO_READ.md](WHAT_TO_READ.md), [AUDIT.md](AUDIT.md), and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full declaration-by-declaration accounting.

## Module Overview

| File | Declarations | Summary |
| --- | --- | --- |
| `D4Rigidity/Defs.lean` | 25 definitions | Shared Euclidean spaces `Ek`, `E4`, `E3`, `E2`, checkerboard lattices `Dj`, `D4`, `D3`, congruence `IsCongruent`, Hadamard matrix `Q0`, `dualSet`, `shortVectors`, `HasMinNormSq`, `HasCoveringRadiusLe`, `charPhase`, `omega3`, `samplingMatrix`, `rankOneSamplingMatrix`, `rankOnePseudoinverse`, `lambdaSection`, `MProj`, `diskArea`, `projectedPairQuotient`, `IsRootPairD4`, `distToInt`, `overlapMaj`. |
| `D4Rigidity/Witnesses.lean` | 9 theorems, 11 lemmas | Algebraic `charPhase` identities and non-vacuity witnesses (`D4` subgroup closure, `Dj` minimum squared norm `2`, explicit `60°` root pair in `D4`, `Q0 ∈ O(4)`, `D4_congruent_self`, `MProj > 0`). |
| `D4Rigidity/Part1.lean` | 9 theorems | Localization forcing `d = 1/4` and phase `-1`, 4D/3D ball-volume obstructions (`π²/32 > 1/4`, `π√3/16 > 1/4`), four independent short vectors in every nonzero `v/2 + D₄` coset, covering radius `≤ 1` for `D₄` and `< 1` for `D₄/√2`, 3D section short-pair squared area `< 1`, `2m`-translate periodic section reduction, and exact self-duality `dualSet D4 = Q₀(D₄/√2)`. |
| `D4Rigidity/Part2.lean` | 12 theorems | No short triangles (`d > 1/6`), mod-2 non-collision and triple-sum exclusion, 5-pair circuit in `𝔽₂⁴`, index-3 `l = 4` contradiction, 5-phase cosine bound `5 cos(π/5)` and density bound `d ≤ 1/√20`, 4D cap-overlap integral majorant `overlapMaj` and convexity, polytope overlap sum `< 1/4`, `1/√20 < 3π²/128` contradiction, and covolume `{2, 4}` consequence. |
| `D4Rigidity/Part3.lean` | 10 theorems | Short-triangle primitive cube-root forcing (`1 + χ_u + χ_v = 0`), scaled short-vector triangles in `D₄`, generation of `D₄` by four roots of determinant `±2`, `1/9 ≤ t ≤ 1/√3` and projected short existence (`c < max(1 - t, 1/2)`), four-lines-in-`𝔽₃²` concurrency characterization, four-orthonormal-columns contradiction (`16/3 ≤ 4`), at-most-two-`D₄`-kernels uniqueness, and covolume `{2, 4, 6}` consequence. |
| `D4Rigidity/Part4.lean` | 11 theorems | Both-diagonals-forced quadratic/convexity obstruction (`x < 1/8`) and short-diagonal lift, two-translate cosine and `ζ` bounds (`V ≤ 6.2`), circular-distance four-phase contradiction, one-translate bounds (`V ≤ 6.006`, `r = 1` coefficient `≤ 14/3`, `-p + 2.17τ + 4τ² < -1/3`), `𝔽₃²` expectation properties, complete shared `𝔽₃²` assignment completion, and both-axes-have-short-lifts bound. |
| `D4Rigidity/Part5.lean` | 9 theorems | Rank-one sampling matrix quadratic form and PSD characterization (`m d ≤ ρ`), explicit Moore–Penrose pseudoinverse trace `m - 1_{m d = ρ}` and quadratic-form evaluation, one-site bound `0 ≤ U ≤ 1`, general `ℝ^k` trace bound and `ρ/d` integrality (Theorem 1), section threshold `1/8 < 1/2 - π√3/16 < 1/6`, `d = 1/6` bounds, and `3m`-translate periodic section reduction. |
| `D4Rigidity/Part6.lean` | 8 theorems | Minimal-norm descent and boundary-growth contradiction (`k ≥ 2`), `a = 1` nonintegral uniform excess `c > 0`, `a ≥ 2` strict positive definiteness for non-proportional shifts, section `0.1591` overlap/volume/cap constants, rank-loss-counted-once Hilbert–Schmidt trace inequality, final `0.1591 ≤ d ≤ 0.16` contradiction at `s = 0.00072`, and general finite-mesh singular-value rank perturbation inequality `β²(rank A - rank(A+E)) ≤ ‖E‖_{HS}²`. |
| `D4Rigidity/Part7.lean` | 7 theorems | Exact `MProj = 1/(2√3)` identity, even integral Gram determinant `det ≥ 3` (`det ≡ 0, 3 mod 4`) and `D₄` root-plane characterization, limiting coefficient `(√3/2)/3 = MProj`, angular operator-norm threshold `‖A‖ ≤ 1/2`, and tube-covering Cauchy–Schwarz and threshold-excess bounds. |
| `RegistryChallenge.lean` | 66 theorem statements | Standalone definitions and theorem statements (`634` lines, `28,031` bytes) with `sorry` proofs, used as the challenge side of `comparator.json`. |
| `RegistrySolution.lean` | re-export | Publicly imports `D4Rigidity` with zero declarations and zero `sorry`. |
| `PrintAxioms.lean` | 75 axiom prints | Prints axioms for all `75` theorems (`9` witnesses + `66` Part 1–7 theorems). |

## Build and Verification Commands

```bash
lake build D4Rigidity RegistryChallenge RegistrySolution PrintAxioms
lake env lean PrintAxioms.lean
lake --no-cache comparator
LEAN_NUM_THREADS=1 lake env leanchecker D4Rigidity
```

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
