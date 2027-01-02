# Audit Summary

## Machine Verification Record

- **Toolchain:** Lean `v4.37.1` (`leanprover/lean4:v4.37.1`), Mathlib `v4.37.1`.
- **Library size:** `9` modules under `D4Rigidity/` (`4,850` lines), `75` proved theorems (`9` witnesses + `66` compared theorems across Parts 1–7), `25` shared definitions in `D4Rigidity/Defs.lean`.
- **Build check:** `lake build D4Rigidity RegistryChallenge RegistrySolution PrintAxioms` succeeded (`5959` jobs, `0` errors; `0` warnings in `D4Rigidity`, `RegistrySolution`, and `PrintAxioms`; expected `66` `sorry` warnings in `RegistryChallenge.lean` only).
- **Axiom check:** `lake env lean PrintAxioms.lean` checked all `75` theorems; every theorem depends solely on `[propext, Classical.choice, Quot.sound]`. Zero `sorryAx`, zero custom `axiom` declarations, zero `admit`/`native_decide`/`implemented_by`/`extern`/`unsafe`/`csimp`.
- **Comparator check:** `lake --no-cache comparator` verified all `66` theorems in `comparator.json` between `RegistryChallenge` and `RegistrySolution`: both the `nanoda` kernel and Lean's default kernel accepted the solution (`Your solution is okay!`).
- **Independent external kernels (all `75` exported declarations, `5,950,458` NDJSON lines):**
  - `nanoda_bin 0.4.31` (bundled): `45,558` declarations checked, `0` typechecker errors.
  - `nanoda_bin 0.4.32` (standalone): `45,558` declarations checked, `0` typechecker errors.
  - `con-leche --verified`: `43,632` declarations accepted.
  - `con-ron --verified`: `43,632` declarations accepted.
- **Lean kernel re-checker:** `LEAN_NUM_THREADS=1 lake env leanchecker D4Rigidity` exited `0`.
- **Source hygiene:** All `.lean` files begin with the neutral copyright header and `module`, stay well under `10,000` lines (`RegistryChallenge.lean` is `634` lines / `28,031` bytes), contain no `sorryAx` or `debug.skipKernelTC`, and have no symlinks.

## Binder and Default-Value Audit

- **Natural-number binders:** Automated inspection across all `66` compared theorems and `25` definitions flagged `4` positive `ℕ` binders (`m` in `part1_periodic_section_2m_covolume`, `m` in `part5_periodic_section_3m_covolume`, `n` in `part5_theorem1_integrality`, `K` in `part7_tube_covering_cauchy_schwarz`). All four are mathematically intended positive integers.
- **Silent default values:** Automated inspection across all `66` compared statements flagged `15` items (`Real.sqrt` on positive constants or explicitly bounded nonnegative arguments, compact-interval integrals of continuous functions, `Measure.toReal` on an explicitly finite-measure cell `μ C ≠ ⊤`, and `Module.finrank` on finite-dimensional `EuclideanSpace ℂ (Fin n)`). None rests on a silent default value.

## Honest Scope Boundary

### Formalized (75 theorems, all unconditional from standard Lean axioms)
- **Part 1:** Weighted localization sign forcing (`d = 1/4`, phase `-1`), 4D and 3D ball-volume obstructions (`π²/32 > 1/4`, `π√3/16 > 1/4`), four linearly independent short vectors in every nonzero `v/2 + D₄` coset, covering radius `≤ 1` for `D₄` and `< 1` for `D₄/√2`, 3D section short-pair squared area `< 1`, `2m`-translate periodic section reduction, and exact self-duality `dualSet D4 = Q₀(D₄/√2)`.
- **Part 2:** Exclusion of short triangles (`d > 1/6`), mod-2 non-collision and triple-sum exclusion, 5-pair circuit in `𝔽₂⁴`, index-3 `l = 4` contradiction, 5-phase cosine bound `5 cos(π/5)` and `d ≤ 1/√20`, 4D cap-overlap integral bound by convex majorant `overlapMaj`, polytope overlap sum `< 1/4`, numerical contradiction `1/√20 < 3π²/128`, and covolume `{2, 4}` consequence.
- **Part 3:** Short-triangle primitive cube-root forcing, scaled short-vector triangles in `D₄`, root generation with determinant `±2`, `1/9 ≤ t ≤ 1/√3` and projected short lift existence, four-lines-in-`𝔽₃²` concurrency characterization, four-orthonormal-columns contradiction (`16/3 ≤ 4`), at-most-two-`D₄`-kernels uniqueness, and covolume `{2, 4, 6}` consequence.
- **Part 4:** Both-diagonals-forced quadratic/convexity obstruction (`x < 1/8`) and short-diagonal lift, two-translate cosine and `ζ` bounds (`V ≤ 6.2`), circular-distance four-phase contradiction, one-translate bounds (`V ≤ 6.006`, `r = 1` coefficient `≤ 14/3`, `-p + 2.17τ + 4τ² < -1/3`), `𝔽₃²` expectation properties, complete shared `𝔽₃²` assignment completion, and both-axes-have-short-lifts bound.
- **Part 5:** Rank-one sampling matrix quadratic form and PSD characterization (`m d ≤ ρ`), Moore–Penrose pseudoinverse trace `m - 1_{m d = ρ}` and quadratic-form evaluation, one-site bound `0 ≤ U ≤ 1`, general `ℝ^k` trace bound and `ρ/d` integrality (Theorem 1), section threshold `1/8 < 1/2 - π√3/16 < 1/6`, `d = 1/6` bounds, and `3m`-translate periodic section reduction.
- **Part 6:** Minimal-norm descent and boundary-growth contradiction (`k ≥ 2`), `a = 1` nonintegral uniform excess `c > 0`, `a ≥ 2` strict positive definiteness for non-proportional shifts, section `0.1591` overlap/volume/cap constants, rank-loss-counted-once Hilbert–Schmidt trace inequality, final `0.1591 ≤ d ≤ 0.16` contradiction at `s = 0.00072`, and finite-mesh singular-value rank perturbation inequality `β²(rank A - rank(A+E)) ≤ ‖E‖_{HS}²`.
- **Part 7:** Exact `MProj = 1/(2√3)` identity, even integral Gram determinant `det ≥ 3` and `D₄` root-plane characterization, limiting coefficient `(√3/2)/3 = MProj`, angular operator-norm threshold `‖A‖ ≤ 1/2`, and tube-covering Cauchy–Schwarz and threshold-excess bounds.

### Not Formalized in This Release
- Tempered-distribution Fourier transforms, Schwartz-weight Poisson summation, and vague-topology compactness for translation-bounded counting measures.
- Full approximate-patch limit transfers (Parts 1–6, Theorem 2 patch upgrades), shrinking-gap regular-ball stability, and conditional high-density Gaussian energy comparisons.
- External published companion theorems cited by the paper (four-dimensional sphere-packing/separation results, supporting-grid theorems, and local sampling/diffraction precedents).

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
