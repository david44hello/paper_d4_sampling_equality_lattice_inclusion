-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Statement File for 4D Checkerboard Rigidity at the Unit Fourier Gap

Standalone definitions and theorem statements for `lake comparator` verification against
`RegistrySolution.lean`. What is proved is the Lean statement in each declaration below.
-/

@[expose] public section
noncomputable section

namespace D4Rigidity

open Real Complex MeasureTheory
open scoped Pointwise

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

theorem part1_localization_sign {ι : Type*} (S : Finset ι) (w : ι → ℝ) (χ : ι → ℂ)
    (d : ℝ) (hd : 1 / 4 ≤ d)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hχ : ∀ i ∈ S, ‖χ i‖ = 1)
    (hmass : ∑ i ∈ S, w i = 1 / 2 - d)
    (hsum : ∑ i ∈ S, (w i : ℂ) * χ i = -(d : ℂ)) :
    d = 1 / 4 ∧ ∀ i ∈ S, 0 < w i → χ i = -1 := by
  sorry

theorem part1_ball_volume_gt_quarter_4d : (1 / 4 : ℝ) < Real.pi ^ 2 / 32 := by
  sorry

theorem part1_ball_volume_gt_quarter_3d : (1 / 4 : ℝ) < Real.pi * Real.sqrt 3 / 16 := by
  sorry

theorem part1_D4_coset_four_independent_shorts {v : E4} (hv : v ∈ D4)
    (hv2 : v ∉ (2 : ℝ) • D4) :
    ∃ u : Fin 4 → E4,
      (∀ i, u i - (1 / 2 : ℝ) • v ∈ D4) ∧
      (∀ i, ‖u i‖ ^ 2 < 2) ∧
      LinearIndependent ℝ u := by
  sorry

theorem part1_D4_covering_radius_le_one : HasCoveringRadiusLe D4 1 := by
  sorry

theorem part1_D4_div_sqrt2_covering_radius_lt_one :
    ∀ x : E4, ∃ h ∈ ((1 / Real.sqrt 2 : ℝ) • D4), dist x h < 1 := by
  sorry

theorem part1_3d_short_pair_area {a q_sq perp_sq : ℝ}
    (ha : 0 < a) (h2s : Real.sqrt 3 / 2 ≤ 2 * a)
    (hperp : perp_sq ≤ 1 / (2 * Real.sqrt 3 * a))
    (hq_ge : a ^ 2 ≤ q_sq) (hq_le : q_sq ≤ perp_sq + a ^ 2 / 4) :
    Real.sqrt 3 / 4 ≤ a ∧
    a ^ 3 ≤ 2 / (3 * Real.sqrt 3) ∧
    a < Real.sqrt 3 / 2 ∧
    q_sq < 3 / 4 ∧
    4 * (a ^ 2 * perp_sq) ≤ 2 * a / Real.sqrt 3 ∧
    2 * a / Real.sqrt 3 < 1 := by
  sorry

theorem part1_periodic_section_2m_covolume {m : ℕ} (hm : 0 < m) {V : ℝ}
    (hV : V ≤ 4 * (m : ℝ)) : V / (m : ℝ) ≤ 4 := by
  sorry

theorem part1_D4_dual_eq_Q0_scaled :
    dualSet D4 = {v : E4 | ∃ x ∈ D4, ∀ i : Fin 4, v i = (1 / Real.sqrt 2) * (Q0.mulVec x) i} := by
  sorry

theorem part2_no_short_triangles {ι : Type*} (SX SL : Finset ι) (hsub : SL ⊆ SX)
    (w : ι → ℝ) (χu χv : ι → ℂ) (d : ℝ) (hd : 1 / 6 < d)
    (hw : ∀ i ∈ SX, 0 ≤ w i)
    (hχu : ∀ i ∈ SX, ‖χu i‖ = 1) (hχv : ∀ i ∈ SX, ‖χv i‖ = 1)
    (hL_mass : ∑ i ∈ SL, w i = d)
    (hL_u : ∀ i ∈ SL, χu i = 1) (hL_v : ∀ i ∈ SL, χv i = 1)
    (hX_mass : ∑ i ∈ SX, w i = 1 / 2)
    (hmean_u : ∑ i ∈ SX, (w i : ℂ) * χu i = 0)
    (hmean_v : ∑ i ∈ SX, (w i : ℂ) * χv i = 0)
    (hmean_uv : ∑ i ∈ SX, (w i : ℂ) * (χu i * star (χv i)) = 0) :
    False := by
  sorry

theorem part2_no_mod2_collisions_and_triple_sum (K : AddSubgroup E4)
    (hNoTri : ∀ u ∈ K, ∀ v ∈ K, u ≠ 0 → v ≠ 0 → u ≠ v → ‖u‖ < 1 → ‖v‖ < 1 → 1 ≤ ‖u - v‖) :
    (∀ v ∈ K, v ≠ 0 → 1 / 2 ≤ ‖v‖) ∧
    (∀ v ∈ K, v ≠ 0 → ‖v‖ < 1 → ∀ w ∈ K, v ≠ w + w) ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ 0 → v ≠ 0 → ‖u‖ < 1 → ‖v‖ < 1 → u ≠ v → u ≠ -v →
      ∀ w ∈ K, u - v ≠ w + w) ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, ‖u‖ < 1 → ‖v‖ < 1 → ‖w‖ < 1 →
      u ≠ 0 → v ≠ 0 → w ≠ 0 → ∀ q ∈ K, u + v + w ≠ q + q) := by
  sorry

theorem part2_five_circuit_exact_F2 (x : Fin 5 → (Fin 4 → ZMod 2))
    (hbasis : LinearIndependent (ZMod 2) (fun i : Fin 4 => x i.castSucc))
    (hx4 : x 4 = x 0 + x 1 + x 2 + x 3)
    (S : Finset (Fin 4 → ZMod 2))
    (h0 : (0 : Fin 4 → ZMod 2) ∉ S)
    (hmem : ∀ i : Fin 5, x i ∈ S)
    (hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → a + b + c ≠ 0) :
    S = Finset.univ.image x := by
  sorry

theorem part2_index_three_l4_contradiction (x5 : E4) (x : Fin 4 → E4) (k : Fin 4 → ℝ)
    (hx5_ne : x5 ≠ 0)
    (hk : ∀ j, k j = 1 ∨ k j = -1)
    (hx_lt : ∀ j, ‖x j‖ ^ 2 < 1)
    (hrel : (3 : ℝ) • x5 = ∑ j : Fin 4, k j • x j)
    (hno_tri : ∀ j, 1 ≤ ‖x5 - k j • x j‖ ^ 2) :
    False := by
  sorry

theorem part2_five_phase_cosine_bound (t : Fin 5 → ℝ)
    (ht : ∀ i, |t i| ≤ Real.pi)
    (hsum : Real.pi ≤ ∑ i : Fin 5, |t i|) :
    ∑ i : Fin 5, Real.cos (t i) ≤ 5 * Real.cos (Real.pi / 5) := by
  sorry

theorem part2_phase_density_bound {d : ℝ}
    (hphase : -(5 * Real.cos (Real.pi / 5)) * (1 / 2 - d) ≤ -5 * d) :
    d ≤ 1 / Real.sqrt 20 := by
  sorry

theorem part2_cap_overlap_le {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (16 / (3 * Real.pi)) * ∫ t in (Real.sqrt a)..1, (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) ≤
      overlapMaj a := by
  sorry

theorem overlapMaj_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) overlapMaj := by
  sorry

theorem part2_polytope_overlap_sum_lt_quarter (a : Fin 5 → ℝ)
    (_ha0 : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 4 / 5)
    (hmono : a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 ∧ a 3 ≤ a 4)
    (hsum : 4 ≤ (∑ i : Fin 5, a i) + a 0) :
    ∑ i : Fin 5, overlapMaj (a i) < 1 / 4 := by
  sorry

theorem part2_final_numerical_contradiction :
    1 / Real.sqrt 20 < 3 * Real.pi ^ 2 / 128 := by
  sorry

theorem part2_five_overlap_contradiction {d : ℝ} (a : Fin 5 → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 4 / 5)
    (hmono : a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 ∧ a 3 ≤ a 4)
    (hsum : 4 ≤ (∑ i : Fin 5, a i) + a 0)
    (hphase : d ≤ 1 / Real.sqrt 20)
    (hie : (Real.pi ^ 2 / 32) * (1 - ∑ i : Fin 5, overlapMaj (a i)) ≤ d) :
    False := by
  sorry

theorem part2_covolume_two_or_four {m : ℕ} (hm : 1 ≤ m) (h6 : 2 * m < 6) :
    2 * m = 2 ∨ 2 * m = 4 := by
  sorry

theorem unit_sum_zero_cube_roots {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hsum : (1 : ℂ) + z + w = 0) :
    z.re = -(1 / 2) ∧ w.re = -(1 / 2) ∧ w = star z ∧
    z ^ 3 = 1 ∧ w ^ 3 = 1 ∧ z ≠ 1 ∧ w ≠ 1 ∧ z * w = 1 := by
  sorry

theorem part3_short_triangle_cube_roots {ι : Type*} [DecidableEq ι]
    (SX SL : Finset ι) (hsub : SL ⊆ SX)
    (w : ι → ℝ) (χu χv : ι → ℂ)
    (hw : ∀ i ∈ SX, 0 ≤ w i)
    (hχu : ∀ i ∈ SX, ‖χu i‖ = 1) (hχv : ∀ i ∈ SX, ‖χv i‖ = 1)
    (hL_mass : ∑ i ∈ SL, w i = 1 / 6)
    (hL_u : ∀ i ∈ SL, χu i = 1) (hL_v : ∀ i ∈ SL, χv i = 1)
    (hX_mass : ∑ i ∈ SX, w i = 1 / 2)
    (hmean_u : ∑ i ∈ SX, (w i : ℂ) * χu i = 0)
    (hmean_v : ∑ i ∈ SX, (w i : ℂ) * χv i = 0)
    (hmean_uv : ∑ i ∈ SX, (w i : ℂ) * (χu i * star (χv i)) = 0) :
    ∀ i ∈ SX \ SL, 0 < w i → (1 : ℂ) + χu i + χv i = 0 := by
  sorry

theorem part3_D4_scaled_short_in_triangle {v : E4} (hv : v ∈ D4) (hv_lt : ‖v‖ ^ 2 < 18) :
    let x : E4 := (1 / 3 : ℝ) • v
    ∃ δ : E4,
      (1 / 2 : ℝ) • v + δ ∈ D4 ∧
      ‖(1 / 2 : ℝ) • x + δ‖ ^ 2 < 2 ∧
      ‖(1 / 2 : ℝ) • x - δ‖ ^ 2 < 2 := by
  sorry

theorem part3_D4_scaled_shorts_generate_roots (z : E4)
    (hz_pos : 0 < ‖z‖) (hz_le : ‖z‖ ≤ 1)
    (hord : z 0 ≥ z 1 ∧ z 1 ≥ z 2 ∧ z 2 ≥ z 3 ∧ z 3 ≥ 0) :
    (‖z‖ ^ 2 / 2 < z 0 + z 1) ∧
    (‖z‖ ^ 2 / 2 < z 0 + z 2) ∧
    (‖z‖ ^ 2 / 2 < z 0 + z 3) ∧
    (‖z‖ ^ 2 / 2 < z 1 + z 2 ∨ ‖z‖ ^ 2 / 2 < z 0 - z 3) ∧
    |(Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]]).det| = 2 ∧
    |(Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]]).det| = 2 := by
  sorry

theorem part3_two_lifts_of_lt_b_sq {t c y : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (hy0 : 0 ≤ y) (hy_hi : y ≤ Real.sqrt t / 2)
    (hc : c < max (1 - t) (1 / 2)) :
    c < t - y ^ 2 ∨ c < 1 - (Real.sqrt t - y) ^ 2 := by
  sorry

theorem part3_projected_short_exists_covol6 {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (_hc_nn : 0 ≤ c) (hc3 : c ^ 3 ≤ 1 / (18 * t)) :
    c < max (1 - t) (1 / 2) := by
  sorry

theorem part3_four_lines_F3_cover_iff_concurrent (a0 a1 a2 a3 : ZMod 3) :
    (∀ x y : ZMod 3, x = a0 ∨ y = a1 ∨ x + y = a2 ∨ x - y = a3) ↔
      (a2 = a0 + a1 ∧ a3 = a0 - a1) := by
  sorry

theorem part3_four_orthonormal_columns_contradiction {ι : Type*} (SX SL : Finset ι)
    (hsub : SL ⊆ SX) (w : ι → ℝ) (A B : ι → ℂ)
    (hw : ∀ i ∈ SX, 0 ≤ w i)
    (hA : ∀ i ∈ SX, ‖A i‖ = 1) (hB : ∀ i ∈ SX, ‖B i‖ = 1)
    (hX_mass : ∑ i ∈ SX, w i = 1)
    (hL_mass : ∑ i ∈ SL, w i = 1 / 3)
    (hL_A : ∀ i ∈ SL, A i = 1) (hL_B : ∀ i ∈ SL, B i = 1)
    (hmA : ∑ i ∈ SX, (w i : ℂ) * A i = 0)
    (hmB : ∑ i ∈ SX, (w i : ℂ) * B i = 0)
    (hmAB : ∑ i ∈ SX, (w i : ℂ) * (A i * B i) = 0)
    (hmAsB : ∑ i ∈ SX, (w i : ℂ) * (A i * star (B i)) = 0) :
    False := by
  sorry

theorem part3_covolume_two_four_six {m : ℕ} (hm : 1 ≤ m) (h6 : 2 * m ≤ 6) :
    2 * m = 2 ∨ 2 * m = 4 ∨ 2 * m = 6 := by
  sorry

theorem part3_at_most_two_D4_kernels {ξ w₁ w₂ : E4}
    (hw₁ : w₁ ∈ D4) (hw₂ : w₂ ∈ D4)
    (he₁ : ∃ m₁ : ℤ, ‖ξ + w₁‖ ^ 2 = (2 * m₁ : ℝ))
    (he₂ : ∃ m₂ : ℤ, ‖ξ + w₂‖ ^ 2 = (2 * m₂ : ℝ)) :
    ∃ k : ℤ, inner ℝ ξ (w₁ - w₂) = (k : ℝ) := by
  sorry

theorem part4_both_diagonals_x_lt_eighth {x y : ℝ}
    (hy_lo : 3 / 4 ≤ y) (hy_hi : y ≤ 3 / 2)
    (hx_hi : x ≤ (1 + y) / 4)
    (hineq : x ≤ (x + 1 / 8) ^ 2 / 4 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 / (4 * y)) :
    x < 1 / 8 := by
  sorry

theorem part4_parallelogram_short_diagonal {u v : E4} (hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 < 1) :
    ‖u + v‖ ^ 2 < 1 ∨ ‖u - v‖ ^ 2 < 1 := by
  sorry

theorem part4_two_translates_cos_bound {V : ℝ} (hV : V ≤ 6.2) :
    V / 2 - 2 ≤ 1.1 ∧ 1.1 < 2 * Real.cos (Real.pi * (1 / 3 - 19 / 1000)) := by
  sorry

theorem part4_two_translates_zeta_bounds :
    let ε : ℝ := 19 / 1000
    (16 * ε < 1 / 3 - ε) ∧
    (Real.sqrt 73 * ε < 1 / 3 - ε) ∧
    ((1 + Real.sqrt (73 * 3 / 4)) * ε < 1 / 6) ∧
    (ε * (1 + Real.sqrt (40 / 3)) < 1 / 9) ∧
    (ε * (1 + Real.sqrt (19 / 2)) < 1 / 12) := by
  sorry

theorem part4_four_phases_circle_contradiction (x y : ℝ)
    (hx : 1 / 4 < distToInt x)
    (hy : 1 / 4 < distToInt y)
    (hadd : 1 / 4 < distToInt (x + y))
    (hsub : 1 / 4 < distToInt (x - y)) :
    False := by
  sorry

theorem part4_one_translate_bounds {V : ℝ} (hV_lo : 6 < V) (hV_hi : V ≤ 6.006) :
    let p : ℝ := 2 / (V - 2)
    let τ : ℝ := Real.sqrt 0.0045
    (0.4992 < p) ∧
    (3 - 6 * p ≤ 0.0045) ∧
    (τ < 0.0671) ∧
    (8 * 1.155 * τ + (3 + 7.5 + 24) * τ ^ 2 < 0.79) ∧
    (5 * 1.155 * τ + (3 + 2 * Real.sqrt 8 * 1.5 + 16) * τ ^ 2 < 0.52) ∧
    (Real.sqrt (3 / 4) * 5 * 1.155 * τ + (3 + 2 * Real.sqrt 8 * 1.5 + 16) * τ ^ 2 < 0.47) ∧
    (-p + 5 * (2 * Real.pi / 3) * τ < 1) ∧
    (-p + 2.17 * τ + 4 * τ ^ 2 < -(1 / 3)) := by
  sorry

theorem part4_one_translate_r1_coeff {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (hc1 : 3 * t / 4 ≤ c) (hc2 : 1 - 9 * t / 4 ≤ c) :
    let M : ℝ := 1 - 3 * max (1 - t) (1 / 2) / 4
    (4 / 3) * M * (1 / t + 1 / c) ≤ 14 / 3 ∧ (14 / 3 : ℝ) < 2.17 ^ 2 := by
  sorry

theorem part4_one_translate_F3_obs1 {ι : Type*} (S : Finset ι) (w : ι → ℝ) (U V : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum_w : ∑ i ∈ S, w i = 1)
    (hU : ∀ i ∈ S, ‖U i‖ = 1) (hV : ∀ i ∈ S, ‖V i‖ = 1)
    (heU : ∑ i ∈ S, w i * (U i).re < -(1 / 3))
    (heV : ∑ i ∈ S, w i * (V i).re < -(1 / 3))
    (heUV : ∑ i ∈ S, w i * (U i * V i).re < -(1 / 3))
    (heUsV : ∑ i ∈ S, w i * (U i * star (V i)).re < -(1 / 3)) :
    False := by
  sorry

theorem part4_one_translate_F3_obs2 {ι : Type*} (S : Finset ι) (w : ι → ℝ) (A B : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum_w : ∑ i ∈ S, w i = 1)
    (hA : ∀ i ∈ S, ‖A i‖ = 1) (hB : ∀ i ∈ S, ‖B i‖ = 1)
    (heA : 2 / 3 < ∑ i ∈ S, w i * (A i).re)
    (heB : 2 / 3 < ∑ i ∈ S, w i * (B i).re) :
    -(1 / 3 : ℝ) < ∑ i ∈ S, w i * (A i * B i).re := by
  sorry

theorem part4_shared_F3_completion (Fe Ff Fp Fm : Finset (ZMod 3))
    (hFe : Fe.card ≤ 2) (hFf : Ff.card ≤ 2) (hFp : Fp.card ≤ 2) (hFm : Fm.card ≤ 2)
    (hBothAxes : Fp.Nonempty → Fm.Nonempty → Fe.Nonempty ∧ Ff.Nonempty)
    (hObs1 : ∀ x y : ZMod 3, ¬ (x ∈ Fe ∧ y ∈ Ff ∧ x + y ∈ Fp ∧ x - y ∈ Fm))
    (hObs2_ef_p : ∀ x y : ZMod 3, Fe.card = 2 → x ∉ Fe → Ff.card = 2 → y ∉ Ff → x + y ∉ Fp)
    (hObs2_ef_m : ∀ x y : ZMod 3, Fe.card = 2 → x ∉ Fe → Ff.card = 2 → y ∉ Ff → x - y ∉ Fm)
    (hObs2_ep_f : ∀ x s : ZMod 3, Fe.card = 2 → x ∉ Fe → Fp.card = 2 → s ∉ Fp → s - x ∉ Ff)
    (hObs2_em_f : ∀ x d : ZMod 3, Fe.card = 2 → x ∉ Fe → Fm.card = 2 → d ∉ Fm → x - d ∉ Ff)
    (hObs2_fp_e : ∀ y s : ZMod 3, Ff.card = 2 → y ∉ Ff → Fp.card = 2 → s ∉ Fp → s - y ∉ Fe)
    (hObs2_fm_e : ∀ y d : ZMod 3, Ff.card = 2 → y ∉ Ff → Fm.card = 2 → d ∉ Fm → d + y ∉ Fe)
    (hGeom : ∀ x y : ZMod 3, Fp.card = 2 → x + y ∉ Fp → Fm.card = 2 → x - y ∉ Fm →
      Fe ⊆ {x} → Ff ⊆ {y} → x ∉ Fe ∧ y ∉ Ff) :
    ∃ x y : ZMod 3, x ∉ Fe ∧ y ∉ Ff ∧ x + y ∉ Fp ∧ x - y ∉ Fm := by
  sorry

theorem part4_r1_both_axes_short_lifts {t c E F : ℝ}
    (ht_le : t ≤ 1 / Real.sqrt 3)
    (hc_lt : c < max (1 - t) (1 / 2))
    (hEF : E + F < 1 - t / 4)
    (hE : max (1 - t) (1 / 2) - c / 4 ≤ E)
    (hF : max (1 - t) (1 / 2) - c / 4 ≤ F) :
    (t + c) / 4 < 3 * max (1 - t) (1 / 2) / 4 ∧
      E + (t + c) / 4 < 1 ∧ F + (t + c) / 4 < 1 := by
  sorry

theorem part5_rank_one_quad_form {I : Type*} [Fintype I] [DecidableEq I]
    (ρ d : ℝ) (h : I → ℂ) :
    (∑ p : I, ∑ q : I, star (h p) * rankOneSamplingMatrix ρ d I p q * h q).re =
      ρ * (∑ p : I, ‖h p‖ ^ 2) - d * ‖∑ p : I, h p‖ ^ 2 := by
  sorry

theorem part5_rank_one_psd_iff {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    (∀ h : I → ℂ, 0 ≤ (∑ p : I, ∑ q : I, star (h p) * rankOneSamplingMatrix ρ d I p q * h q).re) ↔
      (Fintype.card I : ℝ) * d ≤ ρ := by
  sorry

theorem part5_rank_one_pseudoinverse_trace {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) :
    (rankOnePseudoinverse ρ d I * rankOneSamplingMatrix ρ d I).trace =
      ((Fintype.card I : ℝ) - (if (Fintype.card I : ℝ) * d = ρ then 1 else 0) : ℝ) := by
  sorry

theorem part5_one_site_eval_le_one {U : ℝ} (hU0 : 0 ≤ U) (hUsq : U ^ 2 ≤ U) :
    0 ≤ U ∧ U ≤ 1 := by
  sorry

theorem part5_theorem1_integrality {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : Set X) (m : X → ℕ) (ρ d volB : ℝ)
    (hρ : 0 < ρ) (hd : 0 < d)
    (hC_fin : μ C ≠ ⊤)
    (hm_int : IntegrableOn (fun ξ => (m ξ : ℝ)) C μ)
    (hcrit_meas : MeasurableSet {ξ : X | (m ξ : ℝ) * d = ρ})
    (hvolB : ∫ ξ in C, (m ξ : ℝ) ∂μ = volB)
    (htrace : ∫ ξ in C, ((m ξ : ℝ) - Set.indicator {ξ | (m ξ : ℝ) * d = ρ} (fun _ => (1 : ℝ)) ξ) ∂μ ≤ ρ - d) :
    volB - (μ (C ∩ {ξ | (m ξ : ℝ) * d = ρ})).toReal ≤ ρ - d ∧
    (ρ - volB < d → ∃ n : ℕ, 0 < n ∧ ρ / d = (n : ℝ)) := by
  sorry

theorem part5_section_threshold_integers {d : ℝ} {n : ℕ}
    (hd_pos : 0 < d) (hd_gt : 1 / 2 - Real.pi * Real.sqrt 3 / 16 < d)
    (hn : 1 ≤ n) (hint : (1 / 2) / d = (n : ℝ)) :
    (1 / 8 : ℝ) < 1 / 2 - Real.pi * Real.sqrt 3 / 16 ∧
    1 / 2 - Real.pi * Real.sqrt 3 / 16 < 1 / 6 ∧
    (n = 1 ∨ n = 2 ∨ n = 3) := by
  sorry

theorem part5_section_d_sixth_bounds {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (ht3 : t ^ 3 ≤ 32 / 243)
    (hc_le : c ≤ 8 / (27 * Real.sqrt t)) :
    t < 0.51 ∧
    8 / (27 * Real.sqrt t) ≤ 1 - t ∧
    (8 / (27 * Real.sqrt t) = 1 - t → t = 1 / 9) ∧
    (3 / 4 : ℝ) ^ 2 * (9 * t * c) ≤ (3 / 2) * Real.sqrt t ∧
    (3 / 2 : ℝ) * Real.sqrt t < 25 / 16 ∧
    ((3 / 4 : ℝ) * (9 * (1 / 9)) * ((3 / 4) * (3 * (8 / 9))) = 3 / 2) := by
  sorry

theorem part5_periodic_section_3m_covolume {m : ℕ} (hm : 0 < m) {V : ℝ}
    (hV : V ≤ 6 * (m : ℝ)) : V / (m : ℝ) ≤ 6 := by
  sorry

theorem part5_rank_one_pseudoinverse_eval {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hmd : (Fintype.card I : ℝ) * d ≤ ρ)
    (e : I → ℂ) (he : ∀ p : I, ‖e p‖ = 1) :
    0 ≤ (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re ∧
      ((Fintype.card I : ℝ) * d = ρ →
        d * (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re ≤ 1) := by
  sorry

theorem part6_minimal_norm_descent {k : ℕ} {q v : Ek k} {R : ℝ}
    (hR : 0 < R) (hq : 2 * R ≤ ‖q‖) (hv : v ≠ 0)
    (hball : ‖(-(R / ‖q‖)) • q + v‖ ≤ R) :
    ‖q - v‖ ^ 2 ≤ ‖q‖ ^ 2 + (1 - ‖q‖ / R) * ‖v‖ ^ 2 ∧
    ‖q - v‖ ^ 2 < ‖q‖ ^ 2 := by
  sorry

theorem part6_boundary_growth_contradiction {k : ℕ} (hk : 2 ≤ k)
    {c C s0 : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs0 : 0 < s0)
    (hbound : ∀ s, 0 < s → s < s0 → c * s ≤ C * s ^ (((k : ℝ) + 1) / 2)) :
    False := by
  sorry

theorem part6_theorem2_a1_uniform_excess {k : ℕ} (hk : 2 ≤ k)
    {volB ρ d C_vol C_ov β : ℝ}
    (hCvol : 0 < C_vol) (hCov : 0 ≤ C_ov) (hβ : 0 < β)
    (hgain : ∀ s, 0 < s → s < 1 → volB + C_vol * s ≤ ρ - d + (C_ov / β ^ 2) * s ^ (((k : ℝ) + 1) / 2)) :
    let s : ℝ := min (1 / 2) ((C_vol * β ^ 2 / (2 * (C_ov + 1))) ^ 2)
    0 < (C_vol / 2) * s ∧ volB + (C_vol / 2) * s ≤ ρ - d := by
  sorry

theorem part6_a_ge2_nonproportional_pos_def {k a : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hcrit : (a : ℝ) * b * (Fintype.card I : ℝ) = ρ)
    (v : I → Ek k) (t : Fin a → Ek k)
    (j₁ j₂ : Fin a)
    (hnonprop : ¬ ∃ c : ℂ, ∀ p : I, charPhase (v p) (t j₂) = c * charPhase (v p) (t j₁)) :
    ∀ u : I → ℂ, u ≠ 0 →
      0 < (∑ p : I, ∑ q : I, star (u p) * samplingMatrix b ρ v t p q * u q).re := by
  sorry

theorem part6_section_01591_constants :
    let R : ℝ := Real.sqrt 3 / 4
    let s : ℝ := 0.00072
    (∀ d : ℝ, 0 < d → d < 1 / 6 → ∀ m : ℕ, m ≤ 3 →
      1 + 2 * d / (1 - 2 * d * (m : ℝ)) ≤ lambdaSection d) ∧
    ((27 / 23 : ℝ) * (3 * 2 * Real.pi * (3 * R + 2 * s) ^ 2) / (4 * Real.pi * R ^ 3 / 3) < 111) ∧
    (4 * Real.pi * R ^ 2 * 111 < 262) ∧
    (2 / (1 - 0.868 : ℝ) < 15.16) ∧
    (2 * Real.pi * (R + s) < 2.73) ∧
    (2 * 15.16 * 2.73 / (1.99 : ℝ) ^ 2 < 21) := by
  sorry

theorem part6_rank_loss_counted_once {I : Type*} [Fintype I]
    (W T : Matrix I I ℂ) (θ : I → E3) {l c : ℝ}
    (_hl : 0 ≤ l) (hc : 0 < c)
    (hW_hs : ∑ p : I, ∑ q : I, ‖W p q‖ ^ 2 ≤ l)
    (hW'_hs : ∑ p : I, ∑ q : I, ‖((inner ℝ (θ p) (θ q) : ℝ) : ℂ) * W p q‖ ^ 2 ≤ l)
    (hcross : 0 ≤ ∑ p : I, ∑ q : I, (inner ℝ (θ p) (θ q)) * ‖W p q‖ ^ 2)
    (hsupp : ∀ p q : I, T q p ≠ 0 → c ≤ 1 - inner ℝ (θ p) (θ q)) :
    ‖∑ p : I, ∑ q : I, W p q * T q p‖ ^ 2 ≤
      (2 * l / c ^ 2) * (∑ p : I, ∑ q : I, ‖T q p‖ ^ 2) := by
  sorry

theorem part6_section_01591_contradiction {d : ℝ}
    (hd_lo : 0.1591 ≤ d) (hd_hi : d ≤ 0.16) :
    let s : ℝ := 0.00072
    1 / 2 - d <
      Real.pi * Real.sqrt 3 / 16 + (3 * Real.pi / 4) * s -
        (262 + 21 * (lambdaSection d) ^ 2) * s ^ 2 := by
  sorry

theorem part6_finite_mesh_rank_ineq {n : ℕ}
    (A E : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    {β : ℝ} (hβ : 0 < β)
    (hsv : ∀ u ∈ (LinearMap.ker A)ᗮ, β * ‖u‖ ≤ ‖A u‖) :
    β ^ 2 * ((Module.finrank ℂ (LinearMap.range A) : ℝ) -
        (Module.finrank ℂ (LinearMap.range (A + E)) : ℝ)) ≤
      ∑ i : Fin n, ‖E (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := by
  sorry

theorem part7_MProj_eq_w_sq_div_alpha :
    ((1 / 2 : ℝ) ^ 2) / (Real.sqrt 3 / 2) = MProj := by
  sorry

theorem part7_even_integral_gram_ge_three (a b c : ℤ) (hpos : 0 < 4 * a * c - b ^ 2) :
    ((4 * a * c - b ^ 2) % 4 = 0 ∨ (4 * a * c - b ^ 2) % 4 = 3) ∧
    3 ≤ 4 * a * c - b ^ 2 ∧
    (4 * a * c - b ^ 2 = 3 → 0 < a → a ≤ c → |b| ≤ a → a = 1 ∧ c = 1 ∧ (b = 1 ∨ b = -1)) := by
  sorry

theorem part7_D4_root_plane_char {r₁ r₂ : E4}
    (hr1 : r₁ ∈ D4) (hr2 : r₂ ∈ D4) (hr1_ne : r₁ ≠ 0) (hr2_ne : r₂ ≠ 0)
    (hord : ‖r₁‖ ^ 2 ≤ ‖r₂‖ ^ 2)
    (hred : 2 * |inner ℝ r₁ r₂| ≤ ‖r₁‖ ^ 2)
    (harea : ‖r₁‖ ^ 2 * ‖r₂‖ ^ 2 - (inner ℝ r₁ r₂) ^ 2 = 3) :
    IsRootPairD4 r₁ r₂ := by
  sorry

theorem part7_limiting_coeff_eq_MProj : (Real.sqrt 3 / 2) / 3 = MProj := by
  sorry

theorem part7_angular_threshold_half (A : E2 →L[ℝ] E2) :
    (∀ u v : E2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖A (u - v)‖ ≤ 1) ↔ ‖A‖ ≤ 1 / 2 := by
  sorry

theorem part7_tube_covering_cauchy_schwarz {K : ℕ} (hK_pos : 0 < K)
    (c : Fin K → ℕ) {P dR dL τ : ℝ}
    (hdR : 0 < dR) (hdL : 0 < dL) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1 / 2)
    (hP : ∑ i : Fin K, ((c i : ℝ)) ^ 2 ≤ P)
    (hN : (1 / 2 - τ) * dR * dL ≤ ∑ i : Fin K, (c i : ℝ))
    (hK_le : (K : ℝ) ≤ (Real.sqrt 3 / 2 + τ) * dR) :
    (1 / 2 - τ) ^ 2 / (Real.sqrt 3 / 2 + τ) ≤ P / (dR * dL ^ 2) := by
  sorry

theorem part7_tube_covering_exceeds_threshold {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ MProj - η < (1 / 2 - τ) ^ 2 / (Real.sqrt 3 / 2 + τ) := by
  sorry

end D4Rigidity
