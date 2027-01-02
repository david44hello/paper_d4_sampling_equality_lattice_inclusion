# What to Read

## Short Guide

1. `RegistryChallenge.lean` holds all 25 shared definitions and all 66 compared theorem statements across Parts 1–7 in one standalone file (`634` lines). `RegistrySolution.lean` publicly imports `D4Rigidity` and supplies zero-`sorry` proofs of all 66 statements under the exact same names and types.
2. `D4Rigidity/Defs.lean` defines the same 25 shared objects in the same order for the proof library, and `D4Rigidity/Witnesses.lean` supplies compiled algebraic identities and non-vacuity witnesses (`9` additional theorems).
3. `CLAIM_MAP.tsv` lists every printed part/section claim of version 1 of the paper alongside its exact Lean declaration, scope status (`PROVED` or `NOT FORMALIZED`), comparator status, and notes.
4. `AUDIT.md` records the full machine-check outputs, axiom audit, binder audit, silent-value audit, and an explicit list of what is not formalized.

The comments in this library are short descriptions and do not always repeat every hypothesis. What is proved is the Lean statement below each comment.

## Dictionary Between Paper and Lean

| Paper | Lean (`D4Rigidity/Defs.lean`) |
| --- | --- |
| $\mathbb{R}^k, \mathbb{R}^4, \mathbb{R}^3, \mathbb{R}^2$ | `Ek k`, `E4`, `E3`, `E2` (`EuclideanSpace ℝ (Fin k)`) |
| Checkerboard lattice $D_j = \{m \in \mathbb{Z}^j : \sum m_i \in 2\mathbb{Z}\}$ | `Dj j`, `D4 := Dj 4`, `D3 := Dj 3` |
| Rigid-motion congruence | `IsCongruent S T` |
| Order-two Hadamard block matrix $Q_0 \in O(4)$ | `Q0` |
| Dual lattice $L^*$ | `dualSet L` |
| Short nonzero vectors $\{v \in K \setminus \{0\} : \lvert v\rvert < g\}$ | `shortVectors K g` |
| Minimum squared nonzero norm $\ge m$ | `HasMinNormSq K m` |
| Covering radius $\le r$ | `HasCoveringRadiusLe S r` |
| Cycle-frequency character $\chi_v(x) = e^{2\pi i \langle v, x\rangle}$ | `charPhase v x` |
| Primitive cube root $\omega = e^{2\pi i / 3}$ | `omega3` |
| Multi-translate sampling matrix $A(I)$ (Part 6) | `samplingMatrix b ρ v t` |
| Single-lattice fiber sampling matrix $A_\xi = \rho I - d \mathbf{1}\mathbf{1}^*$ (Part 5) | `rankOneSamplingMatrix ρ d I` |
| Explicit Moore–Penrose pseudoinverse $A_\xi^+$ (Part 5) | `rankOnePseudoinverse ρ d I` |
| Effective inverse-diagonal bound $\lambda(d) = (1 - 4d)/(1 - 6d)$ (Part 6, §V) | `lambdaSection d` |
| Sharp projected-pair constant $M = w^2/\alpha = 1/(2\sqrt{3})$ (Part 7) | `MProj` |
| Closed disk area $\pi r^2$ and normalized pair count $Q_\varepsilon$ (Part 7) | `diskArea r`, `projectedPairQuotient pts πE ε R L` |
| $60^\circ$ root pair in $D_4$ spanning a root plane of area $\sqrt{3}$ | `IsRootPairD4 r₁ r₂` |
| Distance to nearest integer $\lVert x\rVert_{\mathbb{R}/\mathbb{Z}}$ | `distToInt x` |
| Cap-overlap convex majorant $\varphi(a) = 2(1 - \sqrt{a})^{5/2}$ (Part 2, §II.2) | `overlapMaj a` |

## Axioms and Non-Vacuity

- **Axioms:** All 75 theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry` in `D4Rigidity` and `RegistrySolution`.
- **Non-vacuity:** `D4Rigidity/Witnesses.lean` compiles explicit witnesses showing that `Dj j` is a nontrivial additive subgroup of `Ek j` with minimum squared norm `2`, `Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ`, `IsRootPairD4` is inhabited by `(1, 1, 0, 0)` and `(1, 0, 1, 0)`, `D4` is self-congruent, and `0 < MProj`.

## Default Values and Natural-Number Binders

- Every square root appearing in theorem statements is applied either to a positive literal constant (`2`, `3`, `5`, `20`, `0.0045`) or to a variable bounded below by explicit nonnegativity hypotheses in the statement (e.g., `0 ≤ a ≤ 1` in `part2_cap_overlap_le` and `1/4 ≤ a ≤ 1` in `overlapMaj_convexOn`).
- In `part5_theorem1_integrality`, the ambient cell `C` is explicitly assumed to have finite measure (`μ C ≠ ⊤`), the multiplicity function is explicitly integrable on `C`, and the critical level set is explicitly measurable, so neither the Bochner integral nor `ENNReal.toReal` falls back to a silent default value.
- All four `ℕ` binders flagged with `> 0` (`m` in `part1_periodic_section_2m_covolume` and `part5_periodic_section_3m_covolume`, `n` in `part5_theorem1_integrality`, and `K` in `part7_tube_covering_cauchy_schwarz`) represent genuine positive integers (subgroup orders, integer density ratio `ρ/d`, and covering-tube count).

Copyright (C) Dave Goel 2026–now. All rights reserved. See `../LICENSE`.
