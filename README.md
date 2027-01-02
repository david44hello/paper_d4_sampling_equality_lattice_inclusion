# Sufficient Lattice Density or Near-Maximal Projected Pair Counts Force 4D Checkerboard Rigidity at the Unit Fourier Gap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/MZBKS.SNQLK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25780678  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25780677

## Abstract

We prove four purely analytic rigidity theorems for translation-bounded counting measures with an open Fourier gap, requiring no periodicity or structural regularity on the remaining points, and deduce conditional high-density Gaussian optimality of the four-dimensional checkerboard lattice D_4 in the Torquato–Stillinger (2008) conjecture. First, in every dimension k ≥ 2, removing a periodic subconfiguration P (a finite list of a ≥ 1 translates of a full-rank lattice L) of density d from a counting measure with open Fourier gap (ρ, g) (that is, Fourier transform ρ δ_0 on the open ball of radius g) leaves residual density bounded below by an explicit integral F(g/2) of sampling-matrix ranks over a reciprocal fundamental cell; equality forces every period of P to extend to the entire configuration, and when F(g/2) equals the volume of the ball of radius g/2 the inequality is strict, with a uniform positive excess depending only on k, g, and min_{m ≥ 0} |1 - m d/ρ| whenever a = 1 and ρ/d is nonintegral. Second, in ℝ^4 at the unit Fourier gap X̂ = (1/2) δ_0 on the open unit ball, X is congruent to D_4 whenever it contains one translate of a full-rank lattice of covolume at most 6.006 (past the covolume-6 one-third density threshold, where short-label triangles yield either a formal modulo-3 character assignment or a direct supporting-grid branch) or two translates of a common full-rank lattice of covolume at most 6.2, with all remaining points arbitrary. Third, in a single affine three-plane inside a unit-gap configuration X ⊂ ℝ^4, if a contained section Y has the induced three-dimensional Fourier gap Ŷ = (1/2) δ_0 on the open ball of squared radius 3/4 and contains a rank-three lattice translate of density at least 0.1591 (improving the trace-bound threshold 1/2 - π√3/16), then Y is congruent to the three-dimensional checkerboard D_3 and X to D_4. Fourth, in a single product window D_R^E × D_L^F of closed disks of radii R, L in orthogonal two-planes E, F ⊂ ℝ^4, the normalized count of ordered pairs whose orthogonal E-projections π_E differ by at most ε is asymptotically bounded by 1/(2√3) as R, L → ∞ and ε ↓ 0; a sufficiently small absolute deficit from this maximum at large radii forces congruence to D_4, and along a sequence of unit-gap configurations asymptotic equality holds if and only if eventually each configuration is congruent to D_4 and the sine of the largest principal angle from F to a 60° root plane F_0 of that checkerboard satisfies (L/ε) min_{F_0} ||π_E|_{F_0}|| ≤ 1/2 + o(1). Each four-dimensional and section lattice criterion upgrades to a single large approximate lattice patch (with existential tolerances, allowing small omissions, a joint injection with small displacements, unrestricted extra points, and a separate total density count in three dimensions), while the projected-pair criterion uses one qualifying product window with large radii and near-maximal pair count directly; every local criterion gives the sharp uniform (12+o(1))δ bound on first and twenty-fourth squared neighbor distances at gap radius 1-δ, and yields high-density Gaussian comparison against D_4 (with periodic equality forcing congruence) for sufficiently broad kernels under exponential recurrence or one patch or window with a periodic population cap. The unrestricted high-density Gaussian comparison remains open.

## Contents

- `paper/d4_sampling_equality_lattice_inclusion_v1.pdf`: the paper (v1, 37 pages).
- `paper/d4_sampling_equality_lattice_inclusion_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 06:40:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982272** (`2026-12-30 06:46:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
