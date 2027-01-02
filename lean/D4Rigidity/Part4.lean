-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Part3

/-!
# Part 4: Explicit Lattice Inclusion Bounds Through Covolumes 6.006 and 6.2

Formalizes the analytic, geometric, and `𝔽₃²`-combinatorial core of Part 4 (Section 6,
Theorem 1):
- Section I.4: Geometric obstruction when both diagonals are forced: the quadratic/convexity
  inequality ruling out `1/8 ≤ x ≤ (1 + y)/4`, `3/4 ≤ y ≤ 3/2` (`part4_both_diagonals_x_lt_eighth`)
  and the resulting parallelogram-identity short diagonal lift (`part4_parallelogram_short_diagonal`).
- Section II: Two translates (`V ≤ 6.2`): `2 cos(π(1/3 - 19/1000)) > 1.1 ≥ V/2 - 2`, linear
  correction bounds for `r = 3, 2, 1`, and the circular-distance contradiction on four phases
  (`part4_two_translates_cos_bound`, `part4_two_translates_zeta_bounds`,
  `part4_four_phases_circle_contradiction`).
- Section III: One translate (`V ≤ 6.006`): `p = 2/(V - 2) > 0.4992`, `3 - 6p ≤ 0.0045`,
  coupled error bounds for `r = 3, 2, 1` (`-p + 2.17 τ + 4 τ² < -1/3`), and the two `𝔽₃²`
  expectation properties (`part4_one_translate_bounds`, `part4_one_translate_F3_obs1`,
  `part4_one_translate_F3_obs2`).
- Section IV: Shared `𝔽₃²` combinatorial completion proving that any assignment problem with
  at most two exclusions per direction satisfying Observations 1 & 2 and the Section I.4
  geometric obstruction admits a forbidden-free extension (`part4_shared_F3_completion`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-! ## Section I.4: Geometric obstruction when both diagonals are forced -/

/-- Part 4, §I.4: For `1/8 ≤ x ≤ (1 + y) / 4` and `3/4 ≤ y ≤ 3/2`,
`(x + 1/8)² / 4 + (3x/2 + y/4 + 1/16)² / (4y) < x` (endpoint values `-35/768`, `-17/384`,
`-65/768`, `-65/384`, all strictly negative). -/
theorem part4_both_diagonals_x_lt_eighth {x y : ℝ}
    (hy_lo : 3 / 4 ≤ y) (hy_hi : y ≤ 3 / 2)
    (hx_hi : x ≤ (1 + y) / 4)
    (hineq : x ≤ (x + 1 / 8) ^ 2 / 4 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 / (4 * y)) :
    x < 1 / 8 := by
  by_contra hx_lo
  push Not at hx_lo
  have hy_pos : 0 < 4 * y := by linarith
  -- Multiply by 4y > 0:
  -- G(x, y) := y * (x + 1/8)^2 + (3x/2 + y/4 + 1/16)^2 - 4 x y ≥ 0.
  have hG_ge : 0 ≤ y * (x + 1 / 8) ^ 2 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 - 4 * x * y := by
    have hmul : 4 * y * x ≤
        4 * y * ((x + 1 / 8) ^ 2 / 4 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 / (4 * y)) :=
      mul_le_mul_of_nonneg_left hineq hy_pos.le
    have hrhs : 4 * y * ((x + 1 / 8) ^ 2 / 4 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 / (4 * y)) =
        y * (x + 1 / 8) ^ 2 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 := by
      field_simp
    linarith
  -- G is quadratic in x with positive leading coefficient y + 9/4 > 0, so on [1/8, (1+y)/4]
  -- its value is bounded above by max(G(1/8, y), G((1+y)/4, y)).
  -- Compute both endpoints explicitly:
  -- At x = 1/8: G(1/8, y) = y/16 + (y/4 + 1/4)^2 - y/2 = y^2/16 - 5y/16 + 1/16 = (y^2 - 5y + 1)/16.
  -- On [3/4, 3/2], y^2 - 5y + 1 ≤ max(-35/16, -17/4) < 0!
  have hG_left : y * (1 / 8 + 1 / 8) ^ 2 + (3 * (1 / 8) / 2 + y / 4 + 1 / 16) ^ 2 - 4 * (1 / 8) * y < 0 := by
    have : y * (1 / 8 + 1 / 8) ^ 2 + (3 * (1 / 8) / 2 + y / 4 + 1 / 16) ^ 2 - 4 * (1 / 8) * y =
        (y ^ 2 - 5 * y + 1) / 16 := by ring
    rw [this]
    have hq : y ^ 2 - 5 * y + 1 = (y - 3 / 4) * (y - 3 / 2) - (11 / 4) * y - 1 / 8 := by ring
    nlinarith
  -- At x = (1+y)/4: G((1+y)/4, y) = y^3/16 - 27 y^2/64 - 5 y/16 + 49/256 < 0 on [3/4, 3/2]!
  have hG_right : y * ((1 + y) / 4 + 1 / 8) ^ 2 + (3 * ((1 + y) / 4) / 2 + y / 4 + 1 / 16) ^ 2 -
      4 * ((1 + y) / 4) * y < 0 := by
    have heq : y * ((1 + y) / 4 + 1 / 8) ^ 2 + (3 * ((1 + y) / 4) / 2 + y / 4 + 1 / 16) ^ 2 -
        4 * ((1 + y) / 4) * y =
        y ^ 3 / 16 - 27 * y ^ 2 / 64 - 5 * y / 16 + 49 / 256 := by ring
    rw [heq]
    have hy3 : y ^ 3 ≤ (3 / 2) * y ^ 2 := by nlinarith
    nlinarith
  -- Convexity in x: write x = (1 - λ) * (1/8) + λ * ((1+y)/4), or directly use
  -- quadratic identity G(x) = (1 - λ) G(a) + λ G(b) - (y + 9/4) (x - a) (b - x)!
  set a : ℝ := 1 / 8
  set b : ℝ := (1 + y) / 4
  have hba : 0 < b - a := by dsimp [a, b]; linarith
  have hident :
      (b - a) * (y * (x + 1 / 8) ^ 2 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 - 4 * x * y) =
      (b - x) * (y * (a + 1 / 8) ^ 2 + (3 * a / 2 + y / 4 + 1 / 16) ^ 2 - 4 * a * y) +
      (x - a) * (y * (b + 1 / 8) ^ 2 + (3 * b / 2 + y / 4 + 1 / 16) ^ 2 - 4 * b * y) -
      (b - a) * (y + 9 / 4) * (x - a) * (b - x) := by
    dsimp [a, b]; ring
  have hneg1 : (b - x) * (y * (a + 1 / 8) ^ 2 + (3 * a / 2 + y / 4 + 1 / 16) ^ 2 - 4 * a * y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hG_left.le
  have hneg2 : (x - a) * (y * (b + 1 / 8) ^ 2 + (3 * b / 2 + y / 4 + 1 / 16) ^ 2 - 4 * b * y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hG_right.le
  have hstrict : (b - x) * (y * (a + 1 / 8) ^ 2 + (3 * a / 2 + y / 4 + 1 / 16) ^ 2 - 4 * a * y) +
      (x - a) * (y * (b + 1 / 8) ^ 2 + (3 * b / 2 + y / 4 + 1 / 16) ^ 2 - 4 * b * y) < 0 := by
    by_cases hxa : x = a
    · subst hxa; simp only [sub_self, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg hba hG_left
    · have hxa_pos : 0 < x - a := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hxa))
      have h2_neg : (x - a) * (y * (b + 1 / 8) ^ 2 + (3 * b / 2 + y / 4 + 1 / 16) ^ 2 - 4 * b * y) < 0 :=
        mul_neg_of_pos_of_neg hxa_pos hG_right
      linarith
  have hquad_nn : 0 ≤ (b - a) * (y + 9 / 4) * (x - a) * (b - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hba.le (by linarith)) (by linarith)) (by linarith)
  have hlhs_nn : 0 ≤ (b - a) * (y * (x + 1 / 8) ^ 2 + (3 * x / 2 + y / 4 + 1 / 16) ^ 2 - 4 * x * y) :=
    mul_nonneg hba.le hG_ge
  linarith

/-- Part 4, §I.4 (Parallelogram short diagonal lift): if two nearest axis lifts `u, v ∈ ℝ⁴`
have `‖u‖² + ‖v‖² < 1`, then either `‖u + v‖² < 1` or `‖u - v‖² < 1`. -/
theorem part4_parallelogram_short_diagonal {u v : E4} (hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 < 1) :
    ‖u + v‖ ^ 2 < 1 ∨ ‖u - v‖ ^ 2 < 1 := by
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  by_contra h
  push Not at h
  linarith

/-! ## Section II: Two translates (`V ≤ 6.2`) -/

/-- Part 4, §II: With `ε = 19 / 1000` and `σ = 1 / 3 - ε`, we have `2 cos(π σ) > 1.1`,
strictly exceeding `V / 2 - 2` for all `V ≤ 6.2`. -/
theorem part4_two_translates_cos_bound {V : ℝ} (hV : V ≤ 6.2) :
    V / 2 - 2 ≤ 1.1 ∧ 1.1 < 2 * Real.cos (Real.pi * (1 / 3 - 19 / 1000)) := by
  refine ⟨by linarith, ?_⟩
  set x : ℝ := Real.pi * (19 / 1000)
  have hx_pos : 0 < x := by positivity
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_lo : 0.0596 < x := by dsimp [x]; linarith
  have hx_hi : x < 0.0597 := by dsimp [x]; linarith
  -- cos(π/3 - x) = cos(π/3) cos x + sin(π/3) sin x = (1/2) cos x + (√3/2) sin x.
  have hadd : Real.cos (Real.pi * (1 / 3 - 19 / 1000)) =
      (1 / 2) * Real.cos x + (Real.sqrt 3 / 2) * Real.sin x := by
    have heq : Real.pi * (1 / 3 - 19 / 1000) = Real.pi / 3 - x := by dsimp [x]; ring
    rw [heq, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  -- Lower bounds: cos x ≥ 1 - x^2 / 2 and sin x ≥ x - x^3 / 6 (from Mathlib!).
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hsin_ge : x - x ^ 3 / 6 ≤ Real.sin x := (Real.sin_gt_sub_cube hx_pos).le
  have h3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsin_pos : 0 < x - x ^ 3 / 6 := by nlinarith
  rw [hadd]
  nlinarith

/-- Part 4, §II.1: Linear-correction numeric bounds for two translates (`ε = 19 / 1000`):
- `r = 3`: `16 ε < 1/3 - ε`.
- `r = 2`: `√73 * ε < 1/3 - ε` and `(1 + √(73 * 3/4)) * ε < 1/6`.
- `r = 1`: `ε * (1 + √(40/3)) < 1/9` (for `t ≤ 1/3`) and `ε * (1 + √(19/2)) < 1/12` (for `t ≥ 1/3`). -/
theorem part4_two_translates_zeta_bounds :
    let ε : ℝ := 19 / 1000
    (16 * ε < 1 / 3 - ε) ∧
    (Real.sqrt 73 * ε < 1 / 3 - ε) ∧
    ((1 + Real.sqrt (73 * 3 / 4)) * ε < 1 / 6) ∧
    (ε * (1 + Real.sqrt (40 / 3)) < 1 / 9) ∧
    (ε * (1 + Real.sqrt (19 / 2)) < 1 / 12) := by
  intro ε
  have h73 : Real.sqrt 73 < 8.55 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73), Real.sqrt_nonneg 73]
  have h73_34 : Real.sqrt (73 * 3 / 4) < 7.4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 73 * 3 / 4), Real.sqrt_nonneg (73 * 3 / 4)]
  have h40_3 : Real.sqrt (40 / 3) < 3.66 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40 / 3), Real.sqrt_nonneg (40 / 3)]
  have h19_2 : Real.sqrt (19 / 2) < 3.09 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 2), Real.sqrt_nonneg (19 / 2)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [ε] <;> linarith

/-- Part 4, §II.2 (Observation 1 for two translates): Four circular arguments `x, y, x + y, x - y`
cannot all have distance strictly greater than `1/4` from the integers. -/
theorem part4_four_phases_circle_contradiction (x y : ℝ)
    (hx : 1 / 4 < distToInt x)
    (hy : 1 / 4 < distToInt y)
    (hadd : 1 / 4 < distToInt (x + y))
    (hsub : 1 / 4 < distToInt (x - y)) :
    False := by
  set a : ℝ := x - (round x : ℝ)
  set b : ℝ := y - (round y : ℝ)
  have ha_le : |a| ≤ 1 / 2 := abs_sub_round x
  have hb_le : |b| ≤ 1 / 2 := abs_sub_round y
  have ha_gt : 1 / 4 < |a| := hx
  have hb_gt : 1 / 4 < |b| := hy
  -- Helper: distToInt z ≤ |z - k| for every integer k!
  have hdist_le : ∀ (z : ℝ) (k : ℤ), distToInt z ≤ |z - (k : ℝ)| := by
    intro z k
    unfold distToInt
    by_cases hk : k = round z
    · rw [hk]
    · have hsep : (1 : ℝ) ≤ |(k : ℝ) - (round z : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k - round z| := Int.one_le_abs (sub_ne_zero.mpr hk)
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|k - round z| : ℤ) : ℝ) := Int.cast_le.mpr h1
        simpa [Int.cast_abs] using h2
      have htri : |(k : ℝ) - (round z : ℝ)| ≤ |z - (k : ℝ)| + |z - (round z : ℝ)| := by
        have : (k : ℝ) - (round z : ℝ) = (z - (round z : ℝ)) - (z - (k : ℝ)) := by ring
        rw [this]
        calc |(z - (round z : ℝ)) - (z - (k : ℝ))|
            ≤ |z - (round z : ℝ)| + |z - (k : ℝ)| := abs_sub _ _
          _ = |z - (k : ℝ)| + |z - (round z : ℝ)| := add_comm _ _
      have hr : |z - (round z : ℝ)| ≤ 1 / 2 := abs_sub_round z
      linarith
  have hab_sub : distToInt (x - y) ≤ |a - b| := by
    have h := hdist_le (x - y) (round x - round y)
    have heq : x - y - ((round x - round y : ℤ) : ℝ) = a - b := by
      dsimp [a, b]; push_cast; ring
    rwa [heq] at h
  have hab_add : distToInt (x + y) ≤ |a + b| := by
    have h := hdist_le (x + y) (round x + round y)
    have heq : x + y - ((round x + round y : ℤ) : ℝ) = a + b := by
      dsimp [a, b]; push_cast; ring
    rwa [heq] at h
  -- Case split on signs of a and b:
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0] at ha_le ha_gt
    rw [abs_of_nonneg hb0] at hb_le hb_gt
    have : |a - b| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_nonneg ha0] at ha_le ha_gt
    rw [abs_of_neg hb0] at hb_le hb_gt
    have : |a + b| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_neg ha0] at ha_le ha_gt
    rw [abs_of_nonneg hb0] at hb_le hb_gt
    have : |a + b| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_neg ha0] at ha_le ha_gt
    rw [abs_of_neg hb0] at hb_le hb_gt
    have : |a - b| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-! ## Section III: One translate (`V ≤ 6.006`) -/

/-- Part 4, §III.1–2: All explicit numeric bounds for one translate (`6 < V ≤ 6.006`):
- `p = 2 / (V - 2) > 0.4992` and `3 - 6p ≤ 0.0045 = τ²` with `τ = √0.0045 < 0.0671`;
- `r = 3`: `8 * 1.155 * τ + 34.5 * τ² < 0.79` (so `-p + 0.79 < 1`);
- `r = 2`: `5 * 1.155 * τ + (19 + 3 √8) * τ² < 0.52` and `√(3/4) * 5 * 1.155 * τ + (19 + 3 √8) * τ² < 0.47 < p`;
- `r = 1`: `-p + 5 * (2π/3) * τ < 1` and `-p + 2.17 * τ + 4 * τ² < -0.335593 < -1/3`. -/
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
  intro p τ
  have hVm2 : 0 < V - 2 := by linarith
  have hp_gt : 0.4992 < p := by
    dsimp [p]; rw [lt_div_iff₀ hVm2]; linarith
  have h36p : 3 - 6 * p ≤ 0.0045 := by
    dsimp [p]
    have : 3 - 6 * (2 / (V - 2)) = 3 * (V - 6) / (V - 2) := by field_simp; ring
    rw [this, div_le_iff₀ hVm2]
    nlinarith
  have hτ_sq : τ ^ 2 = 0.0045 := Real.sq_sqrt (by norm_num)
  have hτ_lt : τ < 0.0671 := by
    nlinarith [hτ_sq, Real.sqrt_nonneg 0.0045]
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have h8 : Real.sqrt 8 < 2.83 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
  have h34 : Real.sqrt (3 / 4) < 0.867 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.sqrt_nonneg (3 / 4)]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  refine ⟨hp_gt, h36p, hτ_lt, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Part 4, §III.2 (`r = 1` linear coefficient bound `(4/3) M (1/t + 1/c) ≤ 14/3 < 2.17²`):
verified in both regimes `1/9 ≤ t ≤ 1/3` (`c ≥ 1 - 9t/4`) and `1/3 ≤ t ≤ 1/√3` (`c ≥ 3t/4`). -/
theorem part4_one_translate_r1_coeff {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (hc1 : 3 * t / 4 ≤ c) (hc2 : 1 - 9 * t / 4 ≤ c) :
    let M : ℝ := 1 - 3 * max (1 - t) (1 / 2) / 4
    (4 / 3) * M * (1 / t + 1 / c) ≤ 14 / 3 ∧ (14 / 3 : ℝ) < 2.17 ^ 2 := by
  intro M
  refine ⟨?_, by norm_num⟩
  have ht_pos : 0 < t := by linarith
  have hc_pos : 0 < c := by linarith
  by_cases ht13 : t ≤ 1 / 3
  · -- Regime 1: 1/9 ≤ t ≤ 1/3, so max(1-t, 1/2) = 1 - t, M = (1 + 3t)/4, c ≥ 1 - 9t/4 > 0.
    have hM : M = (1 + 3 * t) / 4 := by
      dsimp [M]; rw [max_eq_left (by linarith)]; ring
    have hc_lo : 0 < 1 - 9 * t / 4 := by linarith
    have hinv_c : 1 / c ≤ 1 / (1 - 9 * t / 4) := one_div_le_one_div_of_le hc_lo hc2
    have hM_nn : 0 ≤ (4 / 3) * M := by rw [hM]; linarith
    have hstep : (4 / 3) * M * (1 / t + 1 / c) ≤ (1 + 3 * t) / 3 * (1 / t + 1 / (1 - 9 * t / 4)) := by
      calc (4 / 3) * M * (1 / t + 1 / c)
          ≤ (4 / 3) * M * (1 / t + 1 / (1 - 9 * t / 4)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv_c) hM_nn
        _ = (1 + 3 * t) / 3 * (1 / t + 1 / (1 - 9 * t / 4)) := by rw [hM]; ring
    have hpoly : (1 + 3 * t) / 3 * (1 / t + 1 / (1 - 9 * t / 4)) ≤ 14 / 3 := by
      have hden : 0 < 3 * t * (4 - 9 * t) := by nlinarith
      have hmul : (1 + 3 * t) / 3 * (1 / t + 1 / (1 - 9 * t / 4)) * (3 * t * (4 - 9 * t)) =
          (1 + 3 * t) * (4 - 5 * t) := by
        have h49_eq : 1 - 9 * t / 4 = (4 - 9 * t) / 4 := by ring
        have h49 : 4 - 9 * t ≠ 0 := by linarith
        have h49' : 4 - t * 9 ≠ 0 := by linarith
        rw [h49_eq]
        field_simp [h49, h49', ht_pos.ne']
        ring
      have hconc : (1 + 3 * t) * (4 - 5 * t) ≤ (14 / 3) * (3 * t * (4 - 9 * t)) := by
        have hid : (14 / 3) * (3 * t * (4 - 9 * t)) - (1 + 3 * t) * (4 - 5 * t) =
            (1 / 3 - t) * (111 * t - 12) := by ring
        have hge : 0 ≤ (1 / 3 - t) * (111 * t - 12) := by nlinarith
        linarith
      exact le_of_mul_le_mul_right (by linarith) hden
    linarith
  · push Not at ht13
    -- Regime 2: 1/3 < t ≤ 1/√3, use c ≥ 3t/4 so 1/t + 1/c ≤ 7/(3t),
    -- and (4/3) M * 7/(3t) = (28/9) * (M/t).
    -- For 1/3 < t ≤ 1/2: M/t = (1/(4t) + 3/4) ≤ 3/4 + 3/4 = 3/2, so (28/9)*(3/2) = 14/3!
    -- For t ≥ 1/2: M = 5/8, M/t ≤ 5/4 < 3/2, so (28/9)*(5/4) = 35/9 < 14/3!
    have hinv_c : 1 / c ≤ 4 / (3 * t) := by
      have h1 : 1 / c ≤ 1 / (3 * t / 4) := one_div_le_one_div_of_le (by positivity) hc1
      have h2 : 1 / (3 * t / 4) = 4 / (3 * t) := by field_simp
      linarith
    have hMt : M / t ≤ 3 / 2 := by
      rw [div_le_iff₀ ht_pos]
      dsimp [M]
      by_cases ht12 : t ≤ 1 / 2
      · rw [max_eq_left (by linarith)]; linarith
      · push Not at ht12; rw [max_eq_right (by linarith)]; linarith
    have hM_nn : 0 ≤ M := by
      dsimp [M]
      have h1 : max (1 - t) (1 / 2) ≤ 1 := max_le (by linarith) (by norm_num)
      linarith
    have hsum_inv : 1 / t + 1 / c ≤ 7 / (3 * t) := by
      have : 1 / t + 4 / (3 * t) = 7 / (3 * t) := by field_simp; ring
      linarith
    calc (4 / 3) * M * (1 / t + 1 / c)
        ≤ (4 / 3) * M * (7 / (3 * t)) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = (28 / 9) * (M / t) := by field_simp; ring
      _ ≤ (28 / 9) * (3 / 2) := by linarith
      _ = 14 / 3 := by norm_num

/-- Part 4, §III.3 (Observation 1 for one translate): Four unit random phases `U, V, U V, U star V`
cannot all have expected real part strictly below `-1/3` (else `E ‖1 + U + V + U V‖² < 0`). -/
theorem part4_one_translate_F3_obs1 {ι : Type*} (S : Finset ι) (w : ι → ℝ) (U V : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum_w : ∑ i ∈ S, w i = 1)
    (hU : ∀ i ∈ S, ‖U i‖ = 1) (hV : ∀ i ∈ S, ‖V i‖ = 1)
    (heU : ∑ i ∈ S, w i * (U i).re < -(1 / 3))
    (heV : ∑ i ∈ S, w i * (V i).re < -(1 / 3))
    (heUV : ∑ i ∈ S, w i * (U i * V i).re < -(1 / 3))
    (heUsV : ∑ i ∈ S, w i * (U i * star (V i)).re < -(1 / 3)) :
    False := by
  have hsq : ∀ i ∈ S,
      (‖(1 : ℂ) + U i + V i + U i * V i‖ ^ 2 : ℝ) =
        4 + 4 * (U i).re + 4 * (V i).re + 2 * (U i * V i).re + 2 * (U i * star (V i)).re := by
    intro i hi
    have hfact : (1 : ℂ) + U i + V i + U i * V i = ((1 : ℂ) + U i) * ((1 : ℂ) + V i) := by ring
    rw [hfact, norm_mul, mul_pow]
    have hU2 : (U i).re ^ 2 + (U i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (U i); rw [hU i hi, Complex.normSq_apply] at h; nlinarith
    have hV2 : (V i).re ^ 2 + (V i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (V i); rw [hV i hi, Complex.normSq_apply] at h; nlinarith
    have hnU : ‖(1 : ℂ) + U i‖ ^ 2 = 2 + 2 * (U i).re := by
      have h := Complex.normSq_eq_norm_sq ((1 : ℂ) + U i); rw [Complex.normSq_apply] at h
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
      nlinarith
    have hnV : ‖(1 : ℂ) + V i‖ ^ 2 = 2 + 2 * (V i).re := by
      have h := Complex.normSq_eq_norm_sq ((1 : ℂ) + V i); rw [Complex.normSq_apply] at h
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
      nlinarith
    rw [hnU, hnV]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnn : 0 ≤ ∑ i ∈ S, w i * ‖(1 : ℂ) + U i + V i + U i * V i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ S, w i * ‖(1 : ℂ) + U i + V i + U i * V i‖ ^ 2 =
      4 * (∑ i ∈ S, w i) + 4 * (∑ i ∈ S, w i * (U i).re) + 4 * (∑ i ∈ S, w i * (V i).re) +
      2 * (∑ i ∈ S, w i * (U i * V i).re) + 2 * (∑ i ∈ S, w i * (U i * star (V i)).re) := by
    calc ∑ i ∈ S, w i * ‖(1 : ℂ) + U i + V i + U i * V i‖ ^ 2
        = ∑ i ∈ S, w i * (4 + 4 * (U i).re + 4 * (V i).re + 2 * (U i * V i).re +
            2 * (U i * star (V i)).re) := Finset.sum_congr rfl fun i hi => by rw [hsq i hi]
      _ = _ := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Part 4, §III.3 (Observation 2 for one translate): If two unit random phases `A, B` satisfy
`E Re A > 2/3` and `E Re B > 2/3`, then `E Re(A B) > -1/9 > -1/3` (so `AB` cannot be short). -/
theorem part4_one_translate_F3_obs2 {ι : Type*} (S : Finset ι) (w : ι → ℝ) (A B : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum_w : ∑ i ∈ S, w i = 1)
    (hA : ∀ i ∈ S, ‖A i‖ = 1) (hB : ∀ i ∈ S, ‖B i‖ = 1)
    (heA : 2 / 3 < ∑ i ∈ S, w i * (A i).re)
    (heB : 2 / 3 < ∑ i ∈ S, w i * (B i).re) :
    -(1 / 3 : ℝ) < ∑ i ∈ S, w i * (A i * B i).re := by
  -- 2 + 2 E Re(AB) = E ‖A + star B‖² ≥ E (Re(A + star B))² ≥ (E Re(A + star B))² > 16/9!
  have hsq : ∀ i ∈ S, (‖A i + star (B i)‖ ^ 2 : ℝ) = 2 + 2 * (A i * B i).re := by
    intro i hi
    have hA2 : (A i).re ^ 2 + (A i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (A i); rw [hA i hi, Complex.normSq_apply] at h; nlinarith
    have hB2 : (B i).re ^ 2 + (B i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (B i); rw [hB i hi, Complex.normSq_apply] at h; nlinarith
    have h := Complex.normSq_eq_norm_sq (A i + star (B i))
    rw [Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re] at h ⊢
    nlinarith
  -- Cauchy-Schwarz: (∑ w_i r_i)² ≤ (∑ w_i) (∑ w_i r_i²) = ∑ w_i r_i² ≤ ∑ w_i ‖A_i + star B_i‖²!
  let r : ι → ℝ := fun i => (A i).re + (B i).re
  have hr_le : ∀ i ∈ S, r i ^ 2 ≤ ‖A i + star (B i)‖ ^ 2 := by
    intro i _
    have h := Complex.normSq_eq_norm_sq (A i + star (B i))
    rw [Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h
    dsimp [r]; nlinarith
  have hcs : (∑ i ∈ S, w i * r i) ^ 2 ≤ ∑ i ∈ S, w i * r i ^ 2 := by
    -- ∑ w_i (r_i - μ)² ≥ 0 where μ = ∑ w_i r_i!
    set μ := ∑ i ∈ S, w i * r i
    have hvar : 0 ≤ ∑ i ∈ S, w i * (r i - μ) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have hexp : ∑ i ∈ S, w i * (r i - μ) ^ 2 = (∑ i ∈ S, w i * r i ^ 2) - μ ^ 2 := by
      have : ∀ i ∈ S, w i * (r i - μ) ^ 2 = w i * r i ^ 2 - 2 * μ * (w i * r i) + μ ^ 2 * w i :=
        fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
      dsimp [μ]; ring
    linarith
  have hr_mean : 4 / 3 < ∑ i ∈ S, w i * r i := by
    have : ∑ i ∈ S, w i * r i = (∑ i ∈ S, w i * (A i).re) + ∑ i ∈ S, w i * (B i).re := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
    linarith
  have hnorm_sum : ∑ i ∈ S, w i * ‖A i + star (B i)‖ ^ 2 =
      2 + 2 * ∑ i ∈ S, w i * (A i * B i).re := by
    calc ∑ i ∈ S, w i * ‖A i + star (B i)‖ ^ 2
        = ∑ i ∈ S, w i * (2 + 2 * (A i * B i).re) := Finset.sum_congr rfl fun i hi => by rw [hsq i hi]
      _ = 2 * (∑ i ∈ S, w i) + 2 * (∑ i ∈ S, w i * (A i * B i).re) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 2 + 2 * ∑ i ∈ S, w i * (A i * B i).re := by rw [hsum_w]; ring
  have hle_norm : ∑ i ∈ S, w i * r i ^ 2 ≤ ∑ i ∈ S, w i * ‖A i + star (B i)‖ ^ 2 :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr_le i hi) (hw i hi)
  nlinarith

/-! ## Section IV: Shared `𝔽₃²` combinatorial completion -/

/-- Finite Boolean kernel for `three_nonempty_subsets_ZMod3`. -/
private lemma three_bool_triples_sdr :
    ∀ (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Bool),
      (a0 || a1 || a2) = true → (b0 || b1 || b2) = true → (c0 || c1 || c2) = true →
      ((if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) ≤ 2) →
      ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) ≤ 2) →
      ((if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) ≤ 2) →
      ((a0 || b0 || c0) = true ∧ (a1 || b1 || c1) = true ∧ (a2 || b2 || c2) = true) →
      ¬ ((a0 && b1 && c2) || (a0 && b2 && c1) || (a1 && b0 && c2) ||
         (a1 && b2 && c0) || (a2 && b0 && c1) || (a2 && b1 && c0)) = true →
      ((!a0 && a1 && a2 && b0 && c0) || (a0 && !a1 && a2 && b1 && c1) || (a0 && a1 && !a2 && b2 && c2) ||
       (!b0 && b1 && b2 && a0 && c0) || (b0 && !b1 && b2 && a1 && c1) || (b0 && b1 && !b2 && a2 && c2) ||
       (!c0 && c1 && c2 && a0 && b0) || (c0 && !c1 && c2 && a1 && b1) || (c0 && c1 && !c2 && a2 && b2)) = true := by
  decide

private lemma finset_zmod3_card_eq (S : Finset (ZMod 3)) :
    S.card = (if (0 : ZMod 3) ∈ S then 1 else 0) +
             (if (1 : ZMod 3) ∈ S then 1 else 0) +
             (if (2 : ZMod 3) ∈ S then 1 else 0) := by
  have h1 : S.card = ∑ x ∈ (Finset.univ : Finset (ZMod 3)), if x ∈ S then 1 else 0 := by
    simp [Finset.sum_ite_mem]
  rw [h1, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

private lemma finset_zmod3_nonempty_bool (S : Finset (ZMod 3)) (h : S.Nonempty) :
    (decide ((0 : ZMod 3) ∈ S) || decide ((1 : ZMod 3) ∈ S) || decide ((2 : ZMod 3) ∈ S)) = true := by
  rcases h with ⟨x, hx⟩
  have hcases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hcases x with rfl | rfl | rfl <;> simp [hx]

/-- Helper: three nonempty subsets `S₁, S₂, S₃ ⊆ ZMod 3` of size `≤ 2` that cover `ZMod 3`
either possess a system of distinct representatives (`y₁ ∈ S₁, y₂ ∈ S₂, y₃ ∈ S₃` pairwise distinct),
or else one of them has size `2` (missing `y₀`) while the other two both equal `{y₀}`. -/
private lemma three_nonempty_subsets_ZMod3 (S1 S2 S3 : Finset (ZMod 3))
    (h1ne : S1.Nonempty) (h2ne : S2.Nonempty) (h3ne : S3.Nonempty)
    (h1 : S1.card ≤ 2) (h2 : S2.card ≤ 2) (h3 : S3.card ≤ 2)
    (hcov : ∀ y : ZMod 3, y ∈ S1 ∨ y ∈ S2 ∨ y ∈ S3) :
    (∃ y1 y2 y3 : ZMod 3, y1 ∈ S1 ∧ y2 ∈ S2 ∧ y3 ∈ S3 ∧ y1 ≠ y2 ∧ y2 ≠ y3 ∧ y1 ≠ y3) ∨
    (∃ y0 : ZMod 3,
      (S1.card = 2 ∧ y0 ∉ S1 ∧ y0 ∈ S2 ∧ y0 ∈ S3) ∨
      (S2.card = 2 ∧ y0 ∉ S2 ∧ y0 ∈ S1 ∧ y0 ∈ S3) ∨
      (S3.card = 2 ∧ y0 ∉ S3 ∧ y0 ∈ S1 ∧ y0 ∈ S2)) := by
  by_contra h
  push Not at h
  rcases h with ⟨hNoSDR, hNoForced⟩
  have hres := three_bool_triples_sdr
    (decide ((0 : ZMod 3) ∈ S1)) (decide ((1 : ZMod 3) ∈ S1)) (decide ((2 : ZMod 3) ∈ S1))
    (decide ((0 : ZMod 3) ∈ S2)) (decide ((1 : ZMod 3) ∈ S2)) (decide ((2 : ZMod 3) ∈ S2))
    (decide ((0 : ZMod 3) ∈ S3)) (decide ((1 : ZMod 3) ∈ S3)) (decide ((2 : ZMod 3) ∈ S3))
    (finset_zmod3_nonempty_bool S1 h1ne) (finset_zmod3_nonempty_bool S2 h2ne)
    (finset_zmod3_nonempty_bool S3 h3ne)
    (by simpa [finset_zmod3_card_eq S1] using h1)
    (by simpa [finset_zmod3_card_eq S2] using h2)
    (by simpa [finset_zmod3_card_eq S3] using h3)
    ⟨by rcases hcov 0 with h' | h' | h' <;> simp [h'],
     by rcases hcov 1 with h' | h' | h' <;> simp [h'],
     by rcases hcov 2 with h' | h' | h' <;> simp [h']⟩
    (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro (((((⟨⟨h0, h1'⟩, h2'⟩ | ⟨⟨h0, h2'⟩, h1'⟩) | ⟨⟨h1', h0⟩, h2'⟩) | ⟨⟨h1', h2'⟩, h0⟩) |
        ⟨⟨h2', h0⟩, h1'⟩) | ⟨⟨h2', h1'⟩, h0⟩)
      · exact (by decide : (0 : ZMod 3) ≠ 2) (hNoSDR 0 1 2 h0 h1' h2' (by decide) (by decide))
      · exact (by decide : (0 : ZMod 3) ≠ 1) (hNoSDR 0 2 1 h0 h2' h1' (by decide) (by decide))
      · exact (by decide : (1 : ZMod 3) ≠ 2) (hNoSDR 1 0 2 h1' h0 h2' (by decide) (by decide))
      · exact (by decide : (1 : ZMod 3) ≠ 0) (hNoSDR 1 2 0 h1' h2' h0 (by decide) (by decide))
      · exact (by decide : (2 : ZMod 3) ≠ 1) (hNoSDR 2 0 1 h2' h0 h1' (by decide) (by decide))
      · exact (by decide : (2 : ZMod 3) ≠ 0) (hNoSDR 2 1 0 h2' h1' h0 (by decide) (by decide)))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hres
  rcases hres with (((((((⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hb0⟩, hc0⟩ | ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hb1⟩, hc1⟩) |
    ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, hb2⟩, hc2⟩) | ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, ha0⟩, hc0⟩) |
    ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, ha1⟩, hc1⟩) | ⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, ha2⟩, hc2⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, ha0⟩, hb0⟩) | ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, ha1⟩, hb1⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, ha2⟩, hb2⟩
  · exact (hNoForced 0).1 (by rw [finset_zmod3_card_eq S1]; simp [ha0, ha1, ha2]) ha0 hb0 hc0
  · exact (hNoForced 1).1 (by rw [finset_zmod3_card_eq S1]; simp [ha0, ha1, ha2]) ha1 hb1 hc1
  · exact (hNoForced 2).1 (by rw [finset_zmod3_card_eq S1]; simp [ha0, ha1, ha2]) ha2 hb2 hc2
  · exact (hNoForced 0).2.1 (by rw [finset_zmod3_card_eq S2]; simp [hb0, hb1, hb2]) hb0 ha0 hc0
  · exact (hNoForced 1).2.1 (by rw [finset_zmod3_card_eq S2]; simp [hb0, hb1, hb2]) hb1 ha1 hc1
  · exact (hNoForced 2).2.1 (by rw [finset_zmod3_card_eq S2]; simp [hb0, hb1, hb2]) hb2 ha2 hc2
  · exact (hNoForced 0).2.2 (by rw [finset_zmod3_card_eq S3]; simp [hc0, hc1, hc2]) hc0 ha0 hb0
  · exact (hNoForced 1).2.2 (by rw [finset_zmod3_card_eq S3]; simp [hc0, hc1, hc2]) hc1 ha1 hb1
  · exact (hNoForced 2).2.2 (by rw [finset_zmod3_card_eq S3]; simp [hc0, hc1, hc2]) hc2 ha2 hb2

/-- Part 4, §IV (Complete `𝔽₃²` combinatorial theorem):
Given forbidden subsets `Fe, Ff, Fp, Fm ⊆ ZMod 3` (each of size at most 2) for the four directions
`e, f, e + f, e - f`, suppose:
1. (Observation 1) No point `(x, y) ∈ 𝔽₃²` lies in all four forbidden sets simultaneously.
2. (Observation 2) Whenever two directions forming an integral basis are forced (size 2),
   their forced values are not forbidden on a direction given by their signed sum.
3. (Section IV, para 3) When both diagonals occur (`Fp.Nonempty ∧ Fm.Nonempty`), both axes have
   short lifts (`Fe.Nonempty ∧ Ff.Nonempty`).
4. (Section I.4 geometric obstruction) If both diagonals are forced (`Fp.card = 2`, `Fm.card = 2`),
   then at their unique common solution `(x₀, y₀)`, we cannot have `Fe ⊆ {x₀} ∧ Ff ⊆ {y₀}` with
   `x₀ ∈ Fe ∨ y₀ ∈ Ff`.
Then there exists `(x, y) : ZMod 3 × ZMod 3` avoiding ALL FOUR forbidden sets! -/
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
  have hmem_z3 : ∀ S : Finset (ZMod 3), S.card ≤ 2 → ∃ v : ZMod 3, v ∉ S := by
    intro S hS
    by_contra h
    push Not at h
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [huniv] at hS
    simp at hS
  have huniq_forced : ∀ (S : Finset (ZMod 3)) (v : ZMod 3), S.card = 2 → v ∉ S →
      ∀ w : ZMod 3, w ≠ v → w ∈ S := by
    intro S v hcard hv w hw
    by_contra hwn
    have hsub : S ⊆ Finset.univ \ {v, w} := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h => hv (h ▸ hz), fun h => hwn (h ▸ hz)⟩
    have hle := Finset.card_le_card hsub
    have h2 : ({v, w} : Finset (ZMod 3)).card = 2 := Finset.card_pair hw.symm
    have hsdiff : (Finset.univ \ ({v, w} : Finset (ZMod 3))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, h2]
    omega
  -- Helper: if S.card ≤ 1 and a ∈ S, then S ⊆ {a}.
  have hsub_singleton : ∀ (S : Finset (ZMod 3)) (a : ZMod 3), S.card ≤ 1 → a ∈ S → S ⊆ {a} := by
    intro S a hcard ha z hz
    rw [Finset.mem_singleton]
    by_contra hne
    have hsub : ({a, z} : Finset (ZMod 3)) ⊆ S := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at this
    omega
  -- Helper: when at most 1 diagonal is nonempty (say Fm = ∅), any 3 sets with Obs2 have a solution!
  have hThreeDirs : ∀ (A B C : Finset (ZMod 3)),
      A.card ≤ 2 → B.card ≤ 2 → C.card ≤ 2 →
      (∀ x y : ZMod 3, A.card = 2 → x ∉ A → B.card = 2 → y ∉ B → x + y ∉ C) →
      (∀ x s : ZMod 3, A.card = 2 → x ∉ A → C.card = 2 → s ∉ C → s - x ∉ B) →
      (∀ y s : ZMod 3, B.card = 2 → y ∉ B → C.card = 2 → s ∉ C → s - y ∉ A) →
      ∃ x y : ZMod 3, x ∉ A ∧ y ∉ B ∧ x + y ∉ C := by
    intro A B C hA hB hC hAB hAC hBC
    by_cases hA2 : A.card = 2
    · obtain ⟨x0, hx0⟩ := hmem_z3 A hA
      by_cases hB2 : B.card = 2
      · obtain ⟨y0, hy0⟩ := hmem_z3 B hB
        exact ⟨x0, y0, hx0, hy0, hAB x0 y0 hA2 hx0 hB2 hy0⟩
      · by_cases hC2 : C.card = 2
        · obtain ⟨s0, hs0⟩ := hmem_z3 C hC
          exact ⟨x0, s0 - x0, hx0, hAC x0 s0 hA2 hx0 hC2 hs0, by simpa using hs0⟩
        · -- B.card ≤ 1 and C.card ≤ 1, so at x = x0, B ∪ (C - x0) has card ≤ 2 < 3!
          let U : Finset (ZMod 3) := B ∪ C.image (fun s => s - x0)
          have hU_le : U.card ≤ 2 := by
            calc U.card ≤ B.card + (C.image (fun s => s - x0)).card := Finset.card_union_le _ _
              _ ≤ B.card + C.card := Nat.add_le_add_left Finset.card_image_le _
              _ ≤ 2 := by omega
          obtain ⟨y0, hy0⟩ := hmem_z3 U hU_le
          refine ⟨x0, y0, hx0, fun h => hy0 (Finset.mem_union_left _ h), fun h => ?_⟩
          exact hy0 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x0 + y0, h, by ring⟩))
    · by_cases hB2 : B.card = 2
      · obtain ⟨y0, hy0⟩ := hmem_z3 B hB
        by_cases hC2 : C.card = 2
        · obtain ⟨s0, hs0⟩ := hmem_z3 C hC
          exact ⟨s0 - y0, y0, hBC y0 s0 hB2 hy0 hC2 hs0, hy0, by simpa using hs0⟩
        · let U : Finset (ZMod 3) := A ∪ C.image (fun s => s - y0)
          have hU_le : U.card ≤ 2 := by
            calc U.card ≤ A.card + (C.image (fun s => s - y0)).card := Finset.card_union_le _ _
              _ ≤ A.card + C.card := Nat.add_le_add_left Finset.card_image_le _
              _ ≤ 2 := by omega
          obtain ⟨x0, hx0⟩ := hmem_z3 U hU_le
          refine ⟨x0, y0, fun h => hx0 (Finset.mem_union_left _ h), hy0, fun h => ?_⟩
          exact hx0 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x0 + y0, h, by ring⟩))
      · obtain ⟨s0, hs0⟩ := hmem_z3 C hC
        let U : Finset (ZMod 3) := A ∪ B.image (fun y => s0 - y)
        have hU_le : U.card ≤ 2 := by
          calc U.card ≤ A.card + (B.image (fun y => s0 - y)).card := Finset.card_union_le _ _
            _ ≤ A.card + B.card := Nat.add_le_add_left Finset.card_image_le _
            _ ≤ 2 := by omega
        obtain ⟨x0, hx0⟩ := hmem_z3 U hU_le
        refine ⟨x0, s0 - x0, fun h => hx0 (Finset.mem_union_left _ h), fun h => ?_, by simpa using hs0⟩
        exact hx0 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s0 - x0, h, by ring⟩))
  -- Case 0: At most one diagonal is nonempty!
  by_cases hFm_empty : Fm = ∅
  · subst hFm_empty
    obtain ⟨x, y, hx, hy, hp⟩ := hThreeDirs Fe Ff Fp hFe hFf hFp hObs2_ef_p hObs2_ep_f hObs2_fp_e
    exact ⟨x, y, hx, hy, hp, by simp⟩
  by_cases hFp_empty : Fp = ∅
  · subst hFp_empty
    -- Apply hThreeDirs to (Fe, -Ff, Fm) via y' = -y!
    let FfNeg : Finset (ZMod 3) := Ff.image (fun y => -y)
    have hFfNeg_card : FfNeg.card = Ff.card :=
      Finset.card_image_of_injective _ neg_injective
    have hmem_neg : ∀ y : ZMod 3, y ∈ FfNeg ↔ -y ∈ Ff := by
      intro y; simp only [FfNeg, Finset.mem_image]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h => ⟨-y, h, neg_neg y⟩⟩
    obtain ⟨x, y', hx, hy', hm⟩ := hThreeDirs Fe FfNeg Fm hFe (by omega) hFm
      (fun x y' h1 hx1 h2 hy2 => by
        have h := hObs2_ef_m x (-y') h1 hx1 (by omega) (by rwa [← hmem_neg])
        simpa [sub_neg_eq_add] using h)
      (fun x d h1 hx1 h2 hd2 => by
        rw [hmem_neg]
        have h := hObs2_em_f x d h1 hx1 h2 hd2
        simpa [neg_sub] using h)
      (fun y' d h1 hy1 h2 hd2 => by
        have h := hObs2_fm_e (-y') d (by omega) (by rwa [← hmem_neg]) h2 hd2
        simpa [sub_eq_add_neg, add_comm] using h)
    exact ⟨x, -y', hx, by rwa [← hmem_neg], by simp, by simpa [sub_neg_eq_add] using hm⟩
  -- Now BOTH diagonals are nonempty, so BOTH axes are nonempty too!
  have hFp_ne : Fp.Nonempty := Finset.ne_empty_iff_nonempty.mp hFp_empty
  have hFm_ne : Fm.Nonempty := Finset.ne_empty_iff_nonempty.mp hFm_empty
  obtain ⟨hFe_ne, hFf_ne⟩ := hBothAxes hFp_ne hFm_ne
  -- Helper for an axis forced (with all 4 sets nonempty):
  have hAxisForced : ∀ (Fa Fb Fc Fd : Finset (ZMod 3)),
      Fb.Nonempty → Fc.Nonempty → Fd.Nonempty →
      Fa.card = 2 → Fb.card ≤ 2 → Fc.card ≤ 2 → Fd.card ≤ 2 →
      (∀ x y : ZMod 3, ¬ (x ∈ Fa ∧ y ∈ Fb ∧ x + y ∈ Fc ∧ x - y ∈ Fd)) →
      (∀ x y : ZMod 3, x ∉ Fa → Fb.card = 2 → y ∉ Fb → x + y ∉ Fc) →
      (∀ x y : ZMod 3, x ∉ Fa → Fb.card = 2 → y ∉ Fb → x - y ∉ Fd) →
      (∀ x s : ZMod 3, x ∉ Fa → Fc.card = 2 → s ∉ Fc → s - x ∉ Fb) →
      (∀ x d : ZMod 3, x ∉ Fa → Fd.card = 2 → d ∉ Fd → x - d ∉ Fb) →
      ∃ x y : ZMod 3, x ∉ Fa ∧ y ∉ Fb ∧ x + y ∉ Fc ∧ x - y ∉ Fd := by
    intro Fa Fb Fc Fd hFb_ne hFc_ne hFd_ne hca hcb hcc hcd ho1 ho2p ho2m ho2cp ho2dm
    obtain ⟨x0, hx0⟩ := hmem_z3 Fa (by omega)
    by_contra hnone
    push Not at hnone
    have hcov : ∀ y : ZMod 3, y ∈ Fb ∨ x0 + y ∈ Fc ∨ x0 - y ∈ Fd := by
      intro y; by_contra h; push Not at h; exact h.2.2 (hnone x0 y hx0 h.1 h.2.1)
    let S1 : Finset (ZMod 3) := Fb
    let S2 : Finset (ZMod 3) := Fc.image (fun s => s - x0)
    let S3 : Finset (ZMod 3) := Fd.image (fun d => x0 - d)
    have hS2_mem : ∀ y, y ∈ S2 ↔ x0 + y ∈ Fc := fun y => by
      simp only [S2, Finset.mem_image]
      exact ⟨by rintro ⟨s, hs, rfl⟩; simpa using hs, fun h => ⟨x0 + y, h, by ring⟩⟩
    have hS3_mem : ∀ y, y ∈ S3 ↔ x0 - y ∈ Fd := fun y => by
      simp only [S3, Finset.mem_image]
      exact ⟨by rintro ⟨d, hd, rfl⟩; simpa using hd, fun h => ⟨x0 - y, h, by ring⟩⟩
    have hS2_card : S2.card = Fc.card :=
      Finset.card_image_of_injective _ (fun a b h => by linear_combination h)
    have hS3_card : S3.card = Fd.card :=
      Finset.card_image_of_injective _ (fun a b h => by linear_combination -h)
    have hU : ∀ y : ZMod 3, y ∈ S1 ∨ y ∈ S2 ∨ y ∈ S3 := fun y => by
      rcases hcov y with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((hS2_mem y).mpr h))
      · exact Or.inr (Or.inr ((hS3_mem y).mpr h))
    rcases three_nonempty_subsets_ZMod3 S1 S2 S3 hFb_ne (hFc_ne.image _) (hFd_ne.image _)
        hcb (by omega) (by omega) hU with
      ⟨y1, y2, y3, h1, h2, h3, h12, h23, h13⟩ | ⟨y0, hcase⟩
    · set b : ZMod 3 := y2 - y1
      have hb_ne : b ≠ 0 := sub_ne_zero.mpr h12.symm
      have hy3_eq : y3 = y1 - b := by
        dsimp [b]
        have h : ∀ a1 a2 a3 : ZMod 3, a1 ≠ a2 → a2 ≠ a3 → a1 ≠ a3 → a3 = a1 - (a2 - a1) := by decide
        exact h y1 y2 y3 h12 h23 h13
      have hx_in : x0 + b ∈ Fa :=
        huniq_forced Fa x0 hca hx0 (x0 + b) (fun h => hb_ne (by simpa using h))
      have hp_in : (x0 + b) + y1 ∈ Fc := by
        have : (x0 + b) + y1 = x0 + y2 := by dsimp [b]; ring
        rw [this]; exact (hS2_mem y2).mp h2
      have hm_in : (x0 + b) - y1 ∈ Fd := by
        have : (x0 + b) - y1 = x0 - y3 := by rw [hy3_eq]; ring
        rw [this]; exact (hS3_mem y3).mp h3
      exact ho1 (x0 + b) y1 ⟨hx_in, h1, hp_in, hm_in⟩
    · rcases hcase with ⟨hc1, hy01, hy02, _⟩ | ⟨hc2, hy02, hy01, _⟩ | ⟨hc3, hy03, hy01, _⟩
      · exact ho2p x0 y0 hx0 hc1 hy01 ((hS2_mem y0).mp hy02)
      · have hs0 : x0 + y0 ∉ Fc := fun h => hy02 ((hS2_mem y0).mpr h)
        have hnot : (x0 + y0) - x0 ∉ Fb := ho2cp x0 (x0 + y0) hx0 (by omega) hs0
        have : y0 ∉ Fb := by simpa using hnot
        exact this hy01
      · have hd0 : x0 - y0 ∉ Fd := fun h => hy03 ((hS3_mem y0).mpr h)
        have hnot : x0 - (x0 - y0) ∉ Fb := ho2dm x0 (x0 - y0) hx0 (by omega) hd0
        have : y0 ∉ Fb := by simpa using hnot
        exact this hy01
  -- Case 1: e is forced (`Fe.card = 2`).
  by_cases hFe2 : Fe.card = 2
  · exact hAxisForced Fe Ff Fp Fm hFf_ne hFp_ne hFm_ne hFe2 hFf hFp hFm hObs1
      (fun x y hx => hObs2_ef_p x y hFe2 hx)
      (fun x y hx => hObs2_ef_m x y hFe2 hx)
      (fun x s hx => hObs2_ep_f x s hFe2 hx)
      (fun x d hx => hObs2_em_f x d hFe2 hx)
  -- Case 2: f is forced (`Ff.card = 2`): swap e and f (negating Fm!).
  by_cases hFf2 : Ff.card = 2
  · let FmNeg : Finset (ZMod 3) := Fm.image (fun d => -d)
    have hFmNeg_card : FmNeg.card = Fm.card := Finset.card_image_of_injective _ neg_injective
    have hmem_neg : ∀ d : ZMod 3, d ∈ FmNeg ↔ -d ∈ Fm := fun d => by
      simp only [FmNeg, Finset.mem_image]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h => ⟨-d, h, neg_neg d⟩⟩
    obtain ⟨y, x, hy, hx, hp, hm⟩ := hAxisForced Ff Fe Fp FmNeg hFe_ne hFp_ne (hFm_ne.image _)
      hFf2 hFe hFp (by omega)
      (fun y x ⟨hy, hx, hp, hm⟩ =>
        hObs1 x y ⟨hx, hy, by rwa [add_comm], by rw [← neg_sub]; exact (hmem_neg _).mp hm⟩)
      (fun y x hy hFe' hx => by rw [add_comm]; exact hObs2_ef_p x y hFe' hx hFf2 hy)
      (fun y x hy hFe' hx => by
        rw [hmem_neg, neg_sub]; exact hObs2_ef_m x y hFe' hx hFf2 hy)
      (fun y s hy => hObs2_fp_e y s hFf2 hy)
      (fun y d hy hFm' hd => by
        have h := hObs2_fm_e y (-d) hFf2 hy (by omega) (by rwa [← hmem_neg])
        simpa [sub_eq_add_neg, add_comm] using h)
    exact ⟨x, y, hx, hy, by rwa [add_comm], by rw [← neg_sub]; rwa [← hmem_neg]⟩
  -- Now NEITHER axis is forced: Fe.card = 1 and Ff.card = 1!
  have hFe1 : Fe.card ≤ 1 := by omega
  have hFf1 : Ff.card ≤ 1 := by omega
  -- Case 3: Neither diagonal is forced either (`Fp.card ≤ 1 ∧ Fm.card ≤ 1`): use Part 3 concurrency!
  by_cases hFp2 : Fp.card = 2
  · by_cases hFm2 : Fm.card = 2
    · -- Case 5: BOTH diagonals are forced (`Fp.card = 2` and `Fm.card = 2`)!
      obtain ⟨s0, hs0⟩ := hmem_z3 Fp hFp
      obtain ⟨d0, hd0⟩ := hmem_z3 Fm hFm
      let x0 : ZMod 3 := 2 * (s0 + d0)
      let y0 : ZMod 3 := 2 * (s0 - d0)
      have hsum0 : x0 + y0 = s0 := by
        dsimp [x0, y0]; have h : ∀ a b : ZMod 3, 2 * (a + b) + 2 * (a - b) = a := by decide
        exact h s0 d0
      have hdiff0 : x0 - y0 = d0 := by
        dsimp [x0, y0]; have h : ∀ a b : ZMod 3, 2 * (a + b) - 2 * (a - b) = b := by decide
        exact h s0 d0
      by_cases hok : x0 ∉ Fe ∧ y0 ∉ Ff
      · exact ⟨x0, y0, hok.1, hok.2, by rwa [hsum0], by rwa [hdiff0]⟩
      · exfalso
        rcases hFe_ne with ⟨a, ha⟩
        rcases hFf_ne with ⟨b, hb⟩
        have hFe_sub : Fe ⊆ {a} := hsub_singleton Fe a hFe1 ha
        have hFf_sub : Ff ⊆ {b} := hsub_singleton Ff b hFf1 hb
        by_cases hax : a = x0
        · subst hax
          by_cases hby : b = y0
          · subst hby
            have ⟨hnx, _⟩ := hGeom x0 y0 hFp2 (by rwa [hsum0]) hFm2 (by rwa [hdiff0]) hFe_sub hFf_sub
            exact hnx ha
          · have hp_in : x0 + b ∈ Fp := huniq_forced Fp s0 hFp2 hs0 (x0 + b)
              (fun h => hby (by linear_combination h - hsum0))
            have hm_in : x0 - b ∈ Fm := huniq_forced Fm d0 hFm2 hd0 (x0 - b)
              (fun h => hby (by linear_combination hdiff0 - h))
            exact hObs1 x0 b ⟨ha, hb, hp_in, hm_in⟩
        · have hx0_not : x0 ∉ Fe := fun h => hax (Finset.mem_singleton.mp (hFe_sub h)).symm
          have hy0_in : y0 ∈ Ff := by tauto
          have hby : b = y0 := (Finset.mem_singleton.mp (hFf_sub hy0_in)).symm
          subst hby
          have hp_in : a + y0 ∈ Fp := huniq_forced Fp s0 hFp2 hs0 (a + y0)
            (fun h => hax (by linear_combination h - hsum0))
          have hm_in : a - y0 ∈ Fm := huniq_forced Fm d0 hFm2 hd0 (a - y0)
            (fun h => hax (by linear_combination h - hdiff0))
          exact hObs1 a y0 ⟨ha, hb, hp_in, hm_in⟩
    · -- Case 4a: ONLY e + f is forced (`Fp.card = 2`, `Fe.card = Ff.card = Fm.card = 1`)!
      have hFm1 : Fm.card ≤ 1 := by omega
      obtain ⟨s0, hs0⟩ := hmem_z3 Fp hFp
      rcases hFe_ne with ⟨a, ha⟩
      rcases hFf_ne with ⟨b, hb⟩
      rcases hFm_ne with ⟨d, hd⟩
      have hFe_sub : Fe ⊆ {a} := hsub_singleton Fe a hFe1 ha
      have hFf_sub : Ff ⊆ {b} := hsub_singleton Ff b hFf1 hb
      have hFm_sub : Fm ⊆ {d} := hsub_singleton Fm d hFm1 hd
      by_contra hnone
      push Not at hnone
      have hcov_line : ∀ x : ZMod 3, x = a ∨ s0 - x = b ∨ x - (s0 - x) = d := by
        intro x
        have h := hnone x (s0 - x)
        have hp_not : x + (s0 - x) ∉ Fp := by simpa using hs0
        by_contra hc; push Not at hc
        rcases hc with ⟨h1, h2, h3⟩
        have hx_not : x ∉ Fe := fun hx => h1 (Finset.mem_singleton.mp (hFe_sub hx))
        have hy_not : s0 - x ∉ Ff := fun hy => h2 (Finset.mem_singleton.mp (hFf_sub hy))
        have hm_not : x - (s0 - x) ∉ Fm := fun hm => h3 (Finset.mem_singleton.mp (hFm_sub hm))
        exact hm_not (h hx_not hy_not hp_not)
      have hab_ne : a + b ≠ s0 := by
        intro heq
        have hex : ∀ a b d s0 : ZMod 3, a + b = s0 → ∃ x : ZMod 3, x ≠ a ∧ s0 - x ≠ b ∧ x - (s0 - x) ≠ d := by decide
        rcases hex a b d s0 heq with ⟨x, h1, h2, h3⟩
        rcases hcov_line x with h | h | h <;> contradiction
      have hab_eq_d : a - b = d := by
        have h : ∀ a b d s0 : ZMod 3, (∀ x : ZMod 3, x = a ∨ s0 - x = b ∨ x - (s0 - x) = d) → a - b = d := by decide
        exact h a b d s0 hcov_line
      have hp_in : a + b ∈ Fp := huniq_forced Fp s0 hFp2 hs0 (a + b) hab_ne
      exact hObs1 a b ⟨ha, hb, hp_in, hab_eq_d ▸ hd⟩
  · by_cases hFm2 : Fm.card = 2
    · -- Case 4b: ONLY e - f is forced (`Fm.card = 2`, `Fe.card = Ff.card = Fp.card = 1`)!
      have hFp1 : Fp.card ≤ 1 := by omega
      obtain ⟨d0, hd0⟩ := hmem_z3 Fm hFm
      rcases hFe_ne with ⟨a, ha⟩
      rcases hFf_ne with ⟨b, hb⟩
      rcases hFp_ne with ⟨s, hs⟩
      have hFe_sub : Fe ⊆ {a} := hsub_singleton Fe a hFe1 ha
      have hFf_sub : Ff ⊆ {b} := hsub_singleton Ff b hFf1 hb
      have hFp_sub : Fp ⊆ {s} := hsub_singleton Fp s hFp1 hs
      by_contra hnone
      push Not at hnone
      have hcov_line : ∀ x : ZMod 3, x = a ∨ x - d0 = b ∨ x + (x - d0) = s := by
        intro x
        have h := hnone x (x - d0)
        have hm_not : x - (x - d0) ∉ Fm := by simpa using hd0
        by_contra hc; push Not at hc
        rcases hc with ⟨h1, h2, h3⟩
        have hx_not : x ∉ Fe := fun hx => h1 (Finset.mem_singleton.mp (hFe_sub hx))
        have hy_not : x - d0 ∉ Ff := fun hy => h2 (Finset.mem_singleton.mp (hFf_sub hy))
        have hp_not : x + (x - d0) ∉ Fp := fun hp => h3 (Finset.mem_singleton.mp (hFp_sub hp))
        exact hm_not (h hx_not hy_not hp_not)
      have hab_ne : a - b ≠ d0 := by
        intro heq
        have hex : ∀ a b s d0 : ZMod 3, a - b = d0 → ∃ x : ZMod 3, x ≠ a ∧ x - d0 ≠ b ∧ x + (x - d0) ≠ s := by decide
        rcases hex a b s d0 heq with ⟨x, h1, h2, h3⟩
        rcases hcov_line x with h | h | h <;> contradiction
      have hab_eq_s : a + b = s := by
        have h : ∀ a b s d0 : ZMod 3, (∀ x : ZMod 3, x = a ∨ x - d0 = b ∨ x + (x - d0) = s) → a + b = s := by decide
        exact h a b s d0 hcov_line
      have hm_in : a - b ∈ Fm := huniq_forced Fm d0 hFm2 hd0 (a - b) hab_ne
      exact hObs1 a b ⟨ha, hb, hab_eq_s ▸ hs, hm_in⟩
    · -- Case 3: NO direction is forced (all four have card 1)! Use Part 3 concurrency!
      have hFp1 : Fp.card ≤ 1 := by omega
      have hFm1 : Fm.card ≤ 1 := by omega
      rcases hFe_ne with ⟨a0, ha0⟩
      rcases hFf_ne with ⟨a1, ha1⟩
      rcases hFp_ne with ⟨a2, ha2⟩
      rcases hFm_ne with ⟨a3, ha3⟩
      have hFe_sub : Fe ⊆ {a0} := hsub_singleton Fe a0 hFe1 ha0
      have hFf_sub : Ff ⊆ {a1} := hsub_singleton Ff a1 hFf1 ha1
      have hFp_sub : Fp ⊆ {a2} := hsub_singleton Fp a2 hFp1 ha2
      have hFm_sub : Fm ⊆ {a3} := hsub_singleton Fm a3 hFm1 ha3
      by_contra hnone
      push Not at hnone
      have hcov_all : ∀ x y : ZMod 3, x = a0 ∨ y = a1 ∨ x + y = a2 ∨ x - y = a3 := by
        intro x y
        by_contra hc; push Not at hc
        rcases hc with ⟨h0, h1, h2, h3⟩
        have hm_not : x - y ∉ Fm := fun hm => h3 (Finset.mem_singleton.mp (hFm_sub hm))
        exact hm_not (hnone x y
          (fun hx => h0 (Finset.mem_singleton.mp (hFe_sub hx)))
          (fun hy => h1 (Finset.mem_singleton.mp (hFf_sub hy)))
          (fun hp => h2 (Finset.mem_singleton.mp (hFp_sub hp))))
      obtain ⟨h2eq, h3eq⟩ := (part3_four_lines_F3_cover_iff_concurrent a0 a1 a2 a3).mp hcov_all
      exact hObs1 a0 a1 ⟨ha0, ha1, h2eq ▸ ha2, h3eq ▸ ha3⟩

/-- Part 4, §IV (Both axes have short lifts when both diagonals occur):
Under the §I.4 bounds (`t ≤ 1/√3`, `3t/4 ≤ c < b² = max(1-t, 1/2)`, `E + F < 1 - t/4`,
`E, F ≥ b² - c/4`), the lifting cost `(t + c)/4` satisfies `(t + c)/4 < 3 b²/4`, and both
axes have short lifts (`E + (t + c)/4 < 1` and `F + (t + c)/4 < 1`). -/
theorem part4_r1_both_axes_short_lifts {t c E F : ℝ}
    (ht_le : t ≤ 1 / Real.sqrt 3)
    (hc_lt : c < max (1 - t) (1 / 2))
    (hEF : E + F < 1 - t / 4)
    (hE : max (1 - t) (1 / 2) - c / 4 ≤ E)
    (hF : max (1 - t) (1 / 2) - c / 4 ≤ F) :
    (t + c) / 4 < 3 * max (1 - t) (1 / 2) / 4 ∧
      E + (t + c) / 4 < 1 ∧ F + (t + c) / 4 < 1 := by
  set b2 : ℝ := max (1 - t) (1 / 2)
  have hb2_half : 1 / 2 ≤ b2 := le_max_right _ _
  have hb2_1mt : 1 - t ≤ b2 := le_max_left _ _
  have hsqrt3 : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have ht_lt_one : t < 1 :=
    lt_of_le_of_lt ht_le (by rw [div_lt_one (by linarith)]; linarith)
  have hcost : (t + c) / 4 < 3 * b2 / 4 := by
    -- t + c < t + b2; if t ≤ 1/2 then t + b2 = 1 ≤ 3/2 ≤ 3 b2; if t > 1/2 then b2 = 1/2, t < 1, t + b2 < 3/2 = 3 b2!
    by_cases ht_half : t ≤ 1 / 2
    · have hb2_eq : b2 = 1 - t := max_eq_left (by linarith)
      linarith
    · have hb2_eq : b2 = 1 / 2 := max_eq_right (by linarith)
      linarith
  have hE_short : E + (t + c) / 4 < 1 := by linarith
  have hF_short : F + (t + c) / 4 < 1 := by linarith
  exact ⟨hcost, hE_short, hF_short⟩

end D4Rigidity
