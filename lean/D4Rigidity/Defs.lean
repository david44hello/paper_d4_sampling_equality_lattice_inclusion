-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Shared Definitions for Lattice Inclusion, Sampling Equality, and Projected Pairs for D4

This file collects the core Euclidean, lattice, phase, sampling-matrix, and projected-pair
definitions shared across all seven parts of the paper
*Sufficient Lattice Density or Near-Maximal Projected Pair Counts Force 4D Checkerboard Rigidity
at the Unit Fourier Gap* (v1).
-/

@[expose] public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-- Euclidean `k`-space `ℝ^k`. -/
abbrev Ek (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Four-dimensional Euclidean space `ℝ^4`. -/
abbrev E4 := Ek 4

/-- Three-dimensional Euclidean space `ℝ^3`. -/
abbrev E3 := Ek 3

/-- Two-dimensional Euclidean space `ℝ^2`. -/
abbrev E2 := Ek 2

/-- The `j`-dimensional checkerboard lattice `D_j = {m ∈ ℤ^j : ∑ m_i ∈ 2ℤ}`. -/
def Dj (j : ℕ) : Set (Ek j) :=
  {x | ∃ z : Fin j → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i, z i)}

/-- The four-dimensional checkerboard lattice `D_4`. -/
abbrev D4 : Set E4 := Dj 4

/-- The three-dimensional checkerboard lattice `D_3`. -/
abbrev D3 : Set E3 := Dj 3

/-- Two sets in `ℝ^k` are congruent if one is the image of the other under a rigid motion
(linear isometry composed with a translation). -/
def IsCongruent {k : ℕ} (S T : Set (Ek k)) : Prop :=
  ∃ (U : Ek k ≃ₗᵢ[ℝ] Ek k) (t : Ek k), (fun x => U x + t) '' S = T

/-- Normalized order-two Hadamard block matrix `Q₀ ∈ O(4)` mapping `√2 D₄` to `H = 2ℤ⁴ ∪ (1+2ℤ)⁴`
and realizing self-duality of `D₄ / √2`. -/
def Q0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 / √2
    | 0, 1 => 1 / √2
    | 1, 0 => 1 / √2
    | 1, 1 => -(1 / √2)
    | 2, 2 => 1 / √2
    | 2, 3 => 1 / √2
    | 3, 2 => 1 / √2
    | 3, 3 => -(1 / √2)
    | _, _ => 0

/-- The dual lattice `L* = {v ∈ ℝ^k : ∀ x ∈ L, ⟪v, x⟫ ∈ ℤ}` of an additive subgroup `L`. -/
def dualSet {k : ℕ} (L : Set (Ek k)) : Set (Ek k) :=
  {v | ∀ x ∈ L, ∃ m : ℤ, inner ℝ v x = (m : ℝ)}

/-- Short nonzero vectors in a set `K ⊆ ℝ^k` of length strictly below `g`. -/
def shortVectors {k : ℕ} (K : Set (Ek k)) (g : ℝ) : Set (Ek k) :=
  {v ∈ K | v ≠ 0 ∧ ‖v‖ < g}

/-- Minimum squared nonzero length predicate: every nonzero `v ∈ K` has `‖v‖^2 ≥ m`. -/
def HasMinNormSq {k : ℕ} (K : Set (Ek k)) (m : ℝ) : Prop :=
  ∀ v ∈ K, v ≠ 0 → m ≤ ‖v‖ ^ 2

/-- Covering radius upper bound: every `x ∈ ℝ^k` lies within distance `r` of some `h ∈ S`. -/
def HasCoveringRadiusLe {k : ℕ} (S : Set (Ek k)) (r : ℝ) : Prop :=
  ∀ x : Ek k, ∃ h ∈ S, dist x h ≤ r

/-- Positive cycle-frequency character `χ_v(x) = exp(2π i ⟪v, x⟫)`. -/
def charPhase {k : ℕ} (v x : Ek k) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v x : ℂ))

/-- Primitive cube root of unity `ω = exp(2π i / 3)`. -/
def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- General multi-translate sampling matrix `A(I)` of Part 6:
`A(I)_{vw} = 1_{v=w} - (b / ρ) ∑_{j=1}^a χ_{w - v}(t_j)`. -/
def samplingMatrix {k a : ℕ} {I : Type*} [DecidableEq I]
    (b ρ : ℝ) (v : I → Ek k) (t : Fin a → Ek k) : Matrix I I ℂ :=
  fun p q =>
    (if p = q then (1 : ℂ) else 0) -
      ((b / ρ : ℝ) : ℂ) * ∑ j : Fin a, charPhase (v q - v p) (t j)

/-- Single-lattice fiber sampling matrix `A_ξ = ρ I - d · 1 1^*` of Part 5. -/
def rankOneSamplingMatrix (ρ d : ℝ) (I : Type*) [DecidableEq I] : Matrix I I ℂ :=
  fun p q => (if p = q then (ρ : ℂ) else 0) - (d : ℂ)

/-- Explicit pseudoinverse `A_ξ^+` of the rank-one perturbation matrix `ρ I - d · 1 1^*`.
When `|I| * d = ρ` it is `ρ⁻¹ (I - |I|⁻¹ 1 1^*)`; otherwise `ρ⁻¹ I + (d / (ρ (ρ - |I| d))) 1 1^*`. -/
def rankOnePseudoinverse (ρ d : ℝ) (I : Type*) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  let m : ℝ := (Fintype.card I : ℝ)
  if m * d = ρ then
    fun p q => ((1 / ρ : ℝ) : ℂ) * ((if p = q then (1 : ℂ) else 0) - ((1 / m : ℝ) : ℂ))
  else
    fun p q =>
      ((1 / ρ : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 0) +
        ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ)

/-- Effective inverse-diagonal bound `λ(d) = (1 - 4d) / (1 - 6d)` in Part 6, Section V. -/
def lambdaSection (d : ℝ) : ℝ := (1 - 4 * d) / (1 - 6 * d)

/-- Sharp asymptotic projected-pair maximum `M = w^2 / α = 1 / (2 √3)` in Part 7. -/
def MProj : ℝ := 1 / (2 * Real.sqrt 3)

/-- Area of a closed planar disk of radius `r`: `|D_r| = π r^2`. -/
def diskArea (r : ℝ) : ℝ := Real.pi * r ^ 2

/-- Normalized ordered close-pair count `Q_ε(pts, π_E, R, L)` in Part 7, counting all ordered
pairs `(p, p')` (including `p = p'`) with `‖π_E(p - p')‖ ≤ ε`. -/
def projectedPairQuotient (pts : Finset E4) (πE : E4 →L[ℝ] E2) (ε R L : ℝ) : ℝ :=
  (((pts ×ˢ pts).filter fun pq => ‖πE (pq.1 - pq.2)‖ ≤ ε).card : ℝ) /
    (diskArea R * (diskArea L) ^ 2)

/-- A pair of roots of `D_4` making angle `60°` (spanning a root plane `F_0` of area `√3`). -/
def IsRootPairD4 (r₁ r₂ : E4) : Prop :=
  r₁ ∈ D4 ∧ r₂ ∈ D4 ∧ ‖r₁‖ ^ 2 = 2 ∧ ‖r₂‖ ^ 2 = 2 ∧ |inner ℝ r₁ r₂| = 1

/-- Real-valued distance to the nearest integer `‖x‖_{ℝ/ℤ} = |x - round x|`. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The convex majorant `φ(a) = 2 (1 - √a)² √(1 - √a)` in Part 2, §II.2. -/
def overlapMaj (a : ℝ) : ℝ := 2 * (1 - Real.sqrt a) ^ 2 * Real.sqrt (1 - Real.sqrt a)

end D4Rigidity
