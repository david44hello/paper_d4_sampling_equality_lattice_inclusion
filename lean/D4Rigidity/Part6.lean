-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Part 6: Equality in a Sampling Density Bound Forces a Periodic Complement, and Section Threshold 0.1591

Formalizes the analytic, matrix-algebraic, and numerical core of Part 6 (Section 8, Theorems 1–2
and Application):
- Section III: Minimal-norm descent inequality `‖q - v‖² ≤ ‖q‖² + (1 - ‖q‖/R) ‖v‖² < ‖q‖²`
  for `‖q‖ ≥ 2R` and `‖(-R/‖q‖)q + v‖ ≤ R` (`part6_minimal_norm_descent`), and the linear vs.
  superlinear boundary-growth contradiction for `k ≥ 2` (`part6_boundary_growth_contradiction`).
- Section IV (Theorem 2):
  - `a = 1`, nonintegral `ρ / d`: explicit uniform positive excess `c(k, C_vol, C_ov, β) > 0`
    (`part6_theorem2_a1_uniform_excess`).
  - `a ≥ 2`: strict positive definiteness and nonvanishing determinant of `A(I)` when two shifts
    give non-proportional phase vectors (`part6_a_ge2_nonproportional_pos_def`).
- Section V (Application, section density `d ≥ 0.1591`):
  - Annulus overlap sum `< 111`, domain volume lower bound `|D| ≥ |B_R| + (3π/4) s - 262 s²`,
    diagonal inverse bound `≤ λ(d) = (1 - 4d)/(1 - 6d)`, cap mass `< 15.16`, overlap `< 2.73 s²`,
    and constant `2 * 15.16 * 2.73 / 1.99² < 21` (`part6_section_01591_constants`).
  - Rank-loss-counted-once Hilbert-Schmidt / trace inequality for `W' = ∑_{j=1}^3 M_j W M_j`
    (`part6_rank_loss_counted_once`).
  - Final concavity and endpoint contradiction ruling out `0.1591 ≤ d ≤ 0.16` at `s = 0.00072`
    (`part6_section_01591_contradiction`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-! ## Section III: Minimal-norm descent and boundary-growth contradiction -/

/-- Part 6, §III (Minimal-norm descent): if `R > 0`, `‖q‖ ≥ 2 R`, `v ≠ 0`, and
`‖(-R / ‖q‖) • q + v‖ ≤ R`, then
`‖q - v‖² ≤ ‖q‖² + (1 - ‖q‖ / R) ‖v‖² < ‖q‖²`. -/
theorem part6_minimal_norm_descent {k : ℕ} {q v : Ek k} {R : ℝ}
    (hR : 0 < R) (hq : 2 * R ≤ ‖q‖) (hv : v ≠ 0)
    (hball : ‖(-(R / ‖q‖)) • q + v‖ ≤ R) :
    ‖q - v‖ ^ 2 ≤ ‖q‖ ^ 2 + (1 - ‖q‖ / R) * ‖v‖ ^ 2 ∧
    ‖q - v‖ ^ 2 < ‖q‖ ^ 2 := by
  have hq_pos : 0 < ‖q‖ := by linarith
  have hball_sq : ‖(-(R / ‖q‖)) • q + v‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg ((-(R / ‖q‖)) • q + v)]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hR hq_pos), inner_smul_left] at hball_sq
  have hnorm_term : (R / ‖q‖ * ‖q‖) ^ 2 = R ^ 2 := by field_simp [hq_pos.ne']
  rw [hnorm_term] at hball_sq
  -- So -2 (R / ‖q‖) ⟪q, v⟫ + ‖v‖² ≤ 0, i.e. ‖v‖² ≤ 2 (R / ‖q‖) ⟪q, v⟫,
  -- multiplying by ‖q‖ / R gives (‖q‖ / R) ‖v‖² ≤ 2 ⟪q, v⟫!
  have hinner : (‖q‖ / R) * ‖v‖ ^ 2 ≤ 2 * inner ℝ q v := by
    have h1 : ‖v‖ ^ 2 ≤ 2 * (R / ‖q‖) * inner ℝ q v := by
      simp only [conj_trivial] at hball_sq; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hq_pos hR).le
    have hrhs : (‖q‖ / R) * (2 * (R / ‖q‖) * inner ℝ q v) = 2 * inner ℝ q v := by
      field_simp [hR.ne', hq_pos.ne']
    linarith
  have hsub_sq : ‖q - v‖ ^ 2 = ‖q‖ ^ 2 - 2 * inner ℝ q v + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hle : ‖q - v‖ ^ 2 ≤ ‖q‖ ^ 2 + (1 - ‖q‖ / R) * ‖v‖ ^ 2 := by linarith
  have hqR_gt : 1 < ‖q‖ / R := by rw [one_lt_div hR]; linarith
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨hle, ?_⟩
  nlinarith

/-- Part 6, §III (Linear vs. superlinear boundary growth contradiction for `k ≥ 2`):
for `k ≥ 2`, `c > 0`, `C ≥ 0`, `s₀ > 0`, we cannot have `c * s ≤ C * s^((k+1)/2)` for all
`s ∈ (0, s₀)`. -/
theorem part6_boundary_growth_contradiction {k : ℕ} (hk : 2 ≤ k)
    {c C s0 : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs0 : 0 < s0)
    (hbound : ∀ s, 0 < s → s < s0 → c * s ≤ C * s ^ (((k : ℝ) + 1) / 2)) :
    False := by
  -- Note (k + 1)/2 ≥ 3/2, so for 0 < s ≤ 1, s^((k+1)/2) ≤ s^(3/2) = s * √s!
  -- Choose s = min(s0 / 2, min(1, (c / (2 * (C + 1)))^2)) > 0!
  let s : ℝ := min (s0 / 2) (min (1 / 2) ((c / (2 * (C + 1))) ^ 2))
  have hs_pos : 0 < s := by
    dsimp [s]; positivity
  have hs_lt_s0 : s < s0 := by
    have : s ≤ s0 / 2 := min_le_left _ _
    linarith
  have hs_le_one : s ≤ 1 := by
    have : s ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hs_le_sq : s ≤ (c / (2 * (C + 1))) ^ 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_le : Real.sqrt s ≤ c / (2 * (C + 1)) := by
    have hnn : 0 ≤ c / (2 * (C + 1)) := by positivity
    calc Real.sqrt s ≤ Real.sqrt ((c / (2 * (C + 1))) ^ 2) := Real.sqrt_le_sqrt hs_le_sq
      _ = c / (2 * (C + 1)) := Real.sqrt_sq hnn
  have hexp_ge : (3 : ℝ) / 2 ≤ ((k : ℝ) + 1) / 2 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_le : s ^ (((k : ℝ) + 1) / 2) ≤ s * Real.sqrt s := by
    have h1 : s ^ (((k : ℝ) + 1) / 2) ≤ s ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le_one hexp_ge
    have h2 : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
      have : ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
      rw [this, Real.rpow_add hs_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith
  have hcs := hbound s hs_pos hs_lt_s0
  have hC_bound : C * (s * Real.sqrt s) ≤ (c / 2) * s := by
    have h1 : C * Real.sqrt s ≤ C * (c / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hsqrt_le hC
    have h2 : C * (c / (2 * (C + 1))) ≤ c / 2 := by
      have hden : 0 < 2 * (C + 1) := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    have h3 : C * Real.sqrt s ≤ c / 2 := le_trans h1 h2
    calc C * (s * Real.sqrt s) = (C * Real.sqrt s) * s := by ring
      _ ≤ (c / 2) * s := mul_le_mul_of_nonneg_right h3 hs_pos.le
  have hcontra : c * s ≤ (c / 2) * s := by
    calc c * s ≤ C * s ^ (((k : ℝ) + 1) / 2) := hcs
      _ ≤ C * (s * Real.sqrt s) := mul_le_mul_of_nonneg_left hpow_le hC
      _ ≤ (c / 2) * s := hC_bound
  nlinarith

/-! ## Section IV (Theorem 2): Uniform excess for `a = 1` and nonvanishing det for `a ≥ 2` -/

/-- Part 6, Theorem 2 (`a = 1`, uniform positive excess):
Given linear ball-volume gain `F(R + s) ≥ volB + C_vol * s` and cap-overlap upper bound
`F(R + s) ≤ ρ - d + (C_ov / β²) * s^((k+1)/2)` for all `s ∈ (0, 1)` (`k ≥ 2`, `β > 0`),
there exists an explicit uniform `c > 0` depending only on `C_vol, C_ov, β` with
`volB + c ≤ ρ - d`. -/
theorem part6_theorem2_a1_uniform_excess {k : ℕ} (hk : 2 ≤ k)
    {volB ρ d C_vol C_ov β : ℝ}
    (hCvol : 0 < C_vol) (hCov : 0 ≤ C_ov) (hβ : 0 < β)
    (hgain : ∀ s, 0 < s → s < 1 → volB + C_vol * s ≤ ρ - d + (C_ov / β ^ 2) * s ^ (((k : ℝ) + 1) / 2)) :
    let s : ℝ := min (1 / 2) ((C_vol * β ^ 2 / (2 * (C_ov + 1))) ^ 2)
    0 < (C_vol / 2) * s ∧ volB + (C_vol / 2) * s ≤ ρ - d := by
  intro s
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt1 : s < 1 := by
    have : s ≤ 1 / 2 := min_le_left _ _
    linarith
  have hs_le_sq : s ≤ (C_vol * β ^ 2 / (2 * (C_ov + 1))) ^ 2 := min_le_right _ _
  have hsqrt_le : Real.sqrt s ≤ C_vol * β ^ 2 / (2 * (C_ov + 1)) := by
    calc Real.sqrt s ≤ Real.sqrt ((C_vol * β ^ 2 / (2 * (C_ov + 1))) ^ 2) :=
          Real.sqrt_le_sqrt hs_le_sq
      _ = C_vol * β ^ 2 / (2 * (C_ov + 1)) := Real.sqrt_sq (by positivity)
  have hexp_ge : (3 : ℝ) / 2 ≤ ((k : ℝ) + 1) / 2 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_le : s ^ (((k : ℝ) + 1) / 2) ≤ s * Real.sqrt s := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt1.le hexp_ge
    have h2 : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
      have : ((3 : ℝ) / 2) = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
      rw [this, Real.rpow_add hs_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    linarith
  have hcap_le : (C_ov / β ^ 2) * (s * Real.sqrt s) ≤ (C_vol / 2) * s := by
    have h1 : (C_ov / β ^ 2) * Real.sqrt s ≤ (C_ov / β ^ 2) * (C_vol * β ^ 2 / (2 * (C_ov + 1))) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have h2 : (C_ov / β ^ 2) * (C_vol * β ^ 2 / (2 * (C_ov + 1))) =
        C_vol * C_ov / (2 * (C_ov + 1)) := by
      have hβ2 : β ^ 2 ≠ 0 := (sq_pos_of_pos hβ).ne'
      field_simp [hβ2]
    have h3 : C_vol * C_ov / (2 * (C_ov + 1)) ≤ C_vol / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have h4 : (C_ov / β ^ 2) * Real.sqrt s ≤ C_vol / 2 := by linarith
    calc (C_ov / β ^ 2) * (s * Real.sqrt s) = ((C_ov / β ^ 2) * Real.sqrt s) * s := by ring
      _ ≤ (C_vol / 2) * s := mul_le_mul_of_nonneg_right h4 hs_pos.le
  have hg := hgain s hs_pos hs_lt1
  have hterm_le : (C_ov / β ^ 2) * s ^ (((k : ℝ) + 1) / 2) ≤ (C_vol / 2) * s := by
    calc (C_ov / β ^ 2) * s ^ (((k : ℝ) + 1) / 2)
        ≤ (C_ov / β ^ 2) * (s * Real.sqrt s) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ (C_vol / 2) * s := hcap_le
  exact ⟨by positivity, by linarith⟩

/-- Part 6, §IV (Theorem 2, `a ≥ 2` nonvanishing determinant):
When `d |I| = ρ` (`a * b * |I| = ρ`) and two shifts `j₁, j₂ : Fin a` produce non-proportional
unit-entry phase vectors `w j₁, w j₂ : I → ℂ` (meaning `¬ ∃ c : ℂ, w j₂ = c • w j₁`),
the sampling matrix `A(I)` satisfies `u^* A(I) u > 0` for every nonzero `u : I → ℂ`
(strictly positive definite, hence `det A(I) ≠ 0`). -/
theorem part6_a_ge2_nonproportional_pos_def {k a : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (hcrit : (a : ℝ) * b * (Fintype.card I : ℝ) = ρ)
    (v : I → Ek k) (t : Fin a → Ek k)
    (j₁ j₂ : Fin a)
    (hnonprop : ¬ ∃ c : ℂ, ∀ p : I, charPhase (v p) (t j₂) = c * charPhase (v p) (t j₁)) :
    ∀ u : I → ℂ, u ≠ 0 →
      0 < (∑ p : I, ∑ q : I, star (u p) * samplingMatrix b ρ v t p q * u q).re := by
  intro u hu_ne
  -- Write w_j(p) = charPhase (v p) (t j), so charPhase (v q - v p) (t j) = w_j(q) * star (w_j(p)).
  let w : Fin a → I → ℂ := fun j p => charPhase (v p) (t j)
  have hw_norm : ∀ j p, ‖w j p‖ = 1 := fun j p => norm_charPhase (v p) (t j)
  have hstar_mul : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith
  -- Compute u^* A(I) u = ∑ |u_p|² - (b/ρ) ∑_j |∑_p star(w_j(p)) u_p|²!
  have hquad : (∑ p : I, ∑ q : I, star (u p) * samplingMatrix b ρ v t p q * u q).re =
      (∑ p : I, ‖u p‖ ^ 2) - (b / ρ) * ∑ j : Fin a, ‖∑ p : I, w j p * u p‖ ^ 2 := by
    have hexp : ∑ p : I, ∑ q : I, star (u p) * samplingMatrix b ρ v t p q * u q =
        (∑ p : I, star (u p) * u p) -
        ((b / ρ : ℝ) : ℂ) * ∑ j : Fin a, star (∑ p : I, w j p * u p) * (∑ q : I, w j q * u q) := by
      unfold samplingMatrix
      have hterm : ∀ p q : I,
          star (u p) * ((if p = q then (1 : ℂ) else 0) -
            ((b / ρ : ℝ) : ℂ) * ∑ j : Fin a, charPhase (v q - v p) (t j)) * u q =
          (if p = q then star (u p) * u p else 0) -
            ((b / ρ : ℝ) : ℂ) * ∑ j : Fin a, (star (w j p * u p)) * (w j q * u q) := by
        intro p q
        have hchar : ∀ j : Fin a,
            star (u p) * charPhase (v q - v p) (t j) * u q =
              star (w j p * u p) * (w j q * u q) := by
          intro j
          dsimp [w]
          rw [charPhase_sub_left]
          simp only [Complex.star_def, map_mul]
          ring
        by_cases hpq : p = q
        · subst hpq; simp only [ite_true, sub_mul, mul_sub, mul_one]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc star (u p) * (((b / ρ : ℝ) : ℂ) * charPhase (v p - v p) (t j)) * u p
              = ((b / ρ : ℝ) : ℂ) * (star (u p) * charPhase (v p - v p) (t j) * u p) := by ring
            _ = ((b / ρ : ℝ) : ℂ) * (star (w j p * u p) * (w j p * u p)) := by rw [hchar j]
        · simp only [hpq, ite_false, zero_sub, mul_neg, neg_mul]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc star (u p) * (((b / ρ : ℝ) : ℂ) * charPhase (v q - v p) (t j)) * u q
              = ((b / ρ : ℝ) : ℂ) * (star (u p) * charPhase (v q - v p) (t j) * u q) := by ring
            _ = ((b / ρ : ℝ) : ℂ) * (star (w j p * u p) * (w j q * u q)) := by rw [hchar j]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 2
      have hswap : (∑ p : I, ∑ q : I, ∑ j : Fin a, star (w j p * u p) * (w j q * u q)) =
          ∑ j : Fin a, ∑ p : I, ∑ q : I, star (w j p * u p) * (w j q * u q) := by
        have h1 : ∀ p : I, (∑ q : I, ∑ j : Fin a, star (w j p * u p) * (w j q * u q)) =
            ∑ j : Fin a, ∑ q : I, star (w j p * u p) * (w j q * u q) := fun _ => Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, star_sum]
    rw [hexp, Complex.sub_re, Complex.re_sum]
    have h1 : ∑ p : I, (star (u p) * u p).re = ∑ p : I, ‖u p‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ => hstar_mul (u p)
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    congr 2
    exact Finset.sum_congr rfl fun j _ => hstar_mul _
  rw [hquad]
  -- By Cauchy-Schwarz, for every j : Fin a, ‖∑_p w_j(p) u_p‖² ≤ |I| * ∑_p ‖u_p‖²!
  have hcs_all : ∀ j : Fin a, ‖∑ p : I, w j p * u p‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 := by
    intro j
    have h1 : ‖∑ p : I, w j p * u p‖ ≤ ∑ p : I, ‖u p‖ := by
      calc ‖∑ p : I, w j p * u p‖ ≤ ∑ p : I, ‖w j p * u p‖ := norm_sum_le _ _
        _ = ∑ p : I, ‖u p‖ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, hw_norm, one_mul]
    have h2 : (∑ p : I, ‖u p‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
        (fun _ => (1 : ℝ)) (fun p => ‖u p‖)
      simpa using h
    nlinarith [norm_nonneg (∑ p : I, w j p * u p)]
  -- Show STRICT inequality for at least one of j₁ or j₂!
  -- Because equality ‖∑ w_j u‖² = |I| ∑ ‖u‖² implies every term w_j(p) u_p is equal (constant)!
  have heq_const : ∀ j : Fin a,
      ‖∑ p : I, w j p * u p‖ ^ 2 = (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 →
      ∃ α : ℂ, ∀ p : I, w j p * u p = α := by
    intro j heq
    have hcard_pos : (0 : ℝ) < (Fintype.card I : ℝ) := by
      by_contra h0
      have hc0 : (Fintype.card I : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [hc0, mul_zero] at hcrit; linarith
    set α : ℂ := (∑ p : I, w j p * u p) / (Fintype.card I : ℂ)
    -- Variance identity: ∑ ‖w_j(p) u_p - α‖² = ∑ ‖u_p‖² - ‖∑ w_j(p) u_p‖² / |I| = 0!
    have hvar : ∑ p : I, ‖w j p * u p - α‖ ^ 2 = 0 := by
      have hexp_p : ∀ p : I,
          ‖w j p * u p - α‖ ^ 2 =
            ‖u p‖ ^ 2 - 2 * (star α * (w j p * u p)).re + ‖α‖ ^ 2 := by
        intro p
        have hn := hstar_mul (w j p * u p - α)
        rw [← hn]
        have hmul_wu : (star (w j p * u p) * (w j p * u p)).re = ‖u p‖ ^ 2 := by
          rw [hstar_mul, norm_mul, hw_norm, one_mul]
        have hmul_α := hstar_mul α
        have hsub : star (w j p * u p - α) * (w j p * u p - α) =
            star (w j p * u p) * (w j p * u p) - star α * (w j p * u p) -
            star (w j p * u p) * α + star α * α := by
          rw [star_sub]; ring
        rw [hsub]
        have hconj_re : (star (w j p * u p) * α).re = (star α * (w j p * u p)).re := by
          have : star (star α * (w j p * u p)) = star (w j p * u p) * α := by simp [mul_comm]
          rw [← this]; exact Complex.conj_re _
        simp only [Complex.add_re, Complex.sub_re, hmul_wu, hmul_α, hconj_re]
        ring
      simp_rw [hexp_p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hre_sum : ∑ p : I, 2 * (star α * (w j p * u p)).re =
          2 * (Fintype.card I : ℝ) * ‖α‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
        have hS : ∑ p : I, w j p * u p = (Fintype.card I : ℂ) * α := by
          dsimp [α]
          have hne : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
            intro hc; rw [hc, Nat.cast_zero, mul_zero] at hcrit; linarith)
          field_simp [hne]
        rw [hS]
        have h1 : star α * ((Fintype.card I : ℂ) * α) = ((Fintype.card I : ℝ) : ℂ) * (star α * α) := by
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hstar_mul]
        ring
      have hα_norm : (Fintype.card I : ℝ) * ‖α‖ ^ 2 = ‖∑ p : I, w j p * u p‖ ^ 2 / (Fintype.card I : ℝ) := by
        dsimp [α]
        rw [norm_div, Complex.norm_natCast, div_pow]
        field_simp [hcard_pos.ne']
      have h2α : 2 * (Fintype.card I : ℝ) * ‖α‖ ^ 2 = 2 * (‖∑ p : I, w j p * u p‖ ^ 2 / (Fintype.card I : ℝ)) := by
        linarith
      rw [hre_sum, h2α, hα_norm, heq]
      field_simp [hcard_pos.ne']
      ring
    refine ⟨α, fun p => ?_⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg _)).mp hvar p (Finset.mem_univ p)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))
  have hstrict_pair :
      ‖∑ p : I, w j₁ p * u p‖ ^ 2 < (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 ∨
      ‖∑ p : I, w j₂ p * u p‖ ^ 2 < (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 := by
    by_contra h
    push Not at h
    have heq1 : ‖∑ p : I, w j₁ p * u p‖ ^ 2 = (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 :=
      le_antisymm (hcs_all j₁) h.1
    have heq2 : ‖∑ p : I, w j₂ p * u p‖ ^ 2 = (Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2 :=
      le_antisymm (hcs_all j₂) h.2
    obtain ⟨α₁, hα₁⟩ := heq_const j₁ heq1
    obtain ⟨α₂, hα₂⟩ := heq_const j₂ heq2
    -- Since u ≠ 0, some u p₀ ≠ 0, so α₁ ≠ 0!
    have hα1_ne : α₁ ≠ 0 := by
      intro h0
      apply hu_ne
      ext p
      have h1 := hα₁ p
      rw [h0] at h1
      have hw_ne : w j₁ p ≠ 0 := by intro h; have := hw_norm j₁ p; rw [h, norm_zero] at this; norm_num at this
      exact (mul_eq_zero.mp h1).resolve_left hw_ne
    -- Wait: u p ≠ 0 for EVERY p (since w j₁ p * u p = α₁ ≠ 0)!
    -- Therefore w j₂ p = (α₂ / α₁) * w j₁ p for EVERY p, contradicting hnonprop!
    apply hnonprop
    refine ⟨α₂ / α₁, fun p => ?_⟩
    have hup_ne : u p ≠ 0 := by intro h0; have := hα₁ p; rw [h0, mul_zero] at this; exact hα1_ne this.symm
    have h1 := hα₁ p
    have h2 := hα₂ p
    have hmul : w j₂ p * (α₁ * u p) = (α₂ * w j₁ p) * u p := by
      calc w j₂ p * (α₁ * u p) = α₁ * (w j₂ p * u p) := by ring
        _ = α₁ * α₂ := by rw [h2]
        _ = α₂ * (w j₁ p * u p) := by rw [h1]; ring
        _ = (α₂ * w j₁ p) * u p := by ring
    have hmul2 : w j₂ p * α₁ = α₂ * w j₁ p := mul_right_cancel₀ hup_ne (by linear_combination hmul)
    rw [div_mul_eq_mul_div, eq_div_iff hα1_ne]
    exact hmul2
  -- Summing over j : Fin a gives strict inequality!
  have hsum_strict : ∑ j : Fin a, ‖∑ p : I, w j p * u p‖ ^ 2 <
      (a : ℝ) * ((Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2) := by
    rcases hstrict_pair with hj | hj
    · have hlt := Finset.sum_lt_sum (fun j _ => hcs_all j) ⟨j₁, Finset.mem_univ _, hj⟩
      simpa using hlt
    · have hlt := Finset.sum_lt_sum (fun j _ => hcs_all j) ⟨j₂, Finset.mem_univ _, hj⟩
      simpa using hlt
  have hfactor : (b / ρ) * ((a : ℝ) * ((Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2)) =
      ∑ p : I, ‖u p‖ ^ 2 := by
    have : (b / ρ) * ((a : ℝ) * (Fintype.card I : ℝ)) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hρ.ne']
      linarith
    calc (b / ρ) * ((a : ℝ) * ((Fintype.card I : ℝ) * ∑ p : I, ‖u p‖ ^ 2))
        = ((b / ρ) * ((a : ℝ) * (Fintype.card I : ℝ))) * ∑ p : I, ‖u p‖ ^ 2 := by ring
      _ = ∑ p : I, ‖u p‖ ^ 2 := by rw [this, one_mul]
  have hmul_lt := mul_lt_mul_of_pos_left hsum_strict (div_pos hb hρ)
  linarith

/-! ## Section V: Section application `d ≥ 0.1591` -/

/-- Part 6, §V.1–3: Exact numerical constants for the trimmed annulus at `R = √3 / 4`, `s = 0.00072`:
1. `1 + 2d / (1 - 2 d m) ≤ λ(d) = (1 - 4d) / (1 - 6d)` for `m ∈ {1, 2, 3}` and `0 < d < 1/6`.
2. `(27 / 23) * (3 * 2 * π * (3 R + 2 s)²) / (4 * π * R³ / 3) < 111` and `4 * π * R² * 111 < 262`.
3. `2 / (1 - 0.868) < 15.16`, `2 * π * (R + s) < 2.73`, and `2 * 15.16 * 2.73 / 1.99² < 21`. -/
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
  intro R s
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h3_hi : Real.sqrt 3 < 1.73206 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hR_lo : 0.43301 < R := by dsimp [R]; linarith
  have hR_hi : R < 0.43302 := by dsimp [R]; linarith
  refine ⟨?_, ?_, ?_, by norm_num, ?_, by norm_num⟩
  · intro d hd0 hd6 m hm
    unfold lambdaSection
    have hden1 : 0 < 1 - 6 * d := by linarith
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have hden2 : 0 < 1 - 2 * d * (m : ℝ) := by nlinarith
    have h1 : 1 + 2 * d / (1 - 2 * d * (m : ℝ)) ≤ 1 + 2 * d / (1 - 6 * d) := by
      have hdiv := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * d) hden1
        (show 1 - 6 * d ≤ 1 - 2 * d * (m : ℝ) by nlinarith)
      linarith
    have h2 : 1 + 2 * d / (1 - 6 * d) = (1 - 4 * d) / (1 - 6 * d) := by
      rw [one_add_div hden1.ne']; ring
    linarith
  · -- Cancel π and check the rational bound on R, s:
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcancel : (27 / 23 : ℝ) * (3 * 2 * Real.pi * (3 * R + 2 * s) ^ 2) / (4 * Real.pi * R ^ 3 / 3) =
        (27 / 23) * (9 / 2) * (3 * R + 2 * s) ^ 2 / R ^ 3 := by
      field_simp [hpi_ne]; ring
    rw [hcancel, div_lt_iff₀ (by positivity)]
    have hR2_gt : 0.18749 < R ^ 2 := by
      have hR2 : R ^ 2 = 3 / 16 := by dsimp [R]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hR3 : 0.0811 < R ^ 3 := by
      have : R ^ 3 = R * R ^ 2 := by ring
      rw [this]; nlinarith [hR_lo, hR2_gt]
    have hnum : (3 * R + 2 * s) ^ 2 < 1.692 := by dsimp [s]; nlinarith
    nlinarith
  · have hR2 : R ^ 2 = 3 / 16 := by
      dsimp [R]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hR2]; linarith
  · dsimp [s]; nlinarith

/-- Part 6, §V.3 (Counting a rank loss only once — exact finite-dimensional matrix inequality):
Let `W : Matrix I I ℂ` be Hermitian with `‖W‖_{HS}² ≤ l`, and let `θ : I → E3` be unit vectors.
Define `W' p q = (⟪θ p, θ q⟫ : ℂ) * W p q` (which equals `(∑_{j=1}^3 M_j W M_j) p q`).
If `‖W'‖_{HS}² ≤ l` and `Re (tr(W * W')) ≥ 0` (which holds whenever `W, W'` are PSD), and
`T : Matrix I I ℂ` is supported on pairs `(p, q)` where `1 - ⟪θ p, θ q⟫ ≥ c > 0`, then:
`‖∑ p, ∑ q, W p q * T q p‖ ≤ √(2 l) * (√(∑ p, ∑ q, ‖T q p‖²)) / c`. -/
theorem part6_rank_loss_counted_once {I : Type*} [Fintype I]
    (W T : Matrix I I ℂ) (θ : I → E3) {l c : ℝ}
    (_hl : 0 ≤ l) (hc : 0 < c)
    (hW_hs : ∑ p : I, ∑ q : I, ‖W p q‖ ^ 2 ≤ l)
    (hW'_hs : ∑ p : I, ∑ q : I, ‖((inner ℝ (θ p) (θ q) : ℝ) : ℂ) * W p q‖ ^ 2 ≤ l)
    (hcross : 0 ≤ ∑ p : I, ∑ q : I, (inner ℝ (θ p) (θ q)) * ‖W p q‖ ^ 2)
    (hsupp : ∀ p q : I, T q p ≠ 0 → c ≤ 1 - inner ℝ (θ p) (θ q)) :
    ‖∑ p : I, ∑ q : I, W p q * T q p‖ ^ 2 ≤
      (2 * l / c ^ 2) * (∑ p : I, ∑ q : I, ‖T q p‖ ^ 2) := by
  -- Step 1: ‖W - W'‖_{HS}² = ∑ |1 - θ_p·θ_q|² |W_{pq}|² ≤ 2 l!
  have hdiff_hs : ∑ p : I, ∑ q : I, ((1 - inner ℝ (θ p) (θ q)) * ‖W p q‖) ^ 2 ≤ 2 * l := by
    have hexp : ∀ p q : I,
        ((1 - inner ℝ (θ p) (θ q)) * ‖W p q‖) ^ 2 =
          ‖W p q‖ ^ 2 + ‖((inner ℝ (θ p) (θ q) : ℝ) : ℂ) * W p q‖ ^ 2 -
          2 * (inner ℝ (θ p) (θ q) * ‖W p q‖ ^ 2) := by
      intro p q
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  -- Step 2: on every entry (p, q), c * ‖W p q * T q p‖ ≤ ((1 - θ_p·θ_q) ‖W p q‖) * ‖T q p‖!
  have hentry : ∀ p q : I,
      c * ‖W p q * T q p‖ ≤ |1 - inner ℝ (θ p) (θ q)| * ‖W p q‖ * ‖T q p‖ := by
    intro p q
    by_cases hT : T q p = 0
    · simp [hT]
    · have hge := hsupp p q hT
      have habs : c ≤ |1 - inner ℝ (θ p) (θ q)| := by
        rw [abs_of_nonneg (by linarith)]; exact hge
      rw [norm_mul]
      calc c * (‖W p q‖ * ‖T q p‖) = c * ‖W p q‖ * ‖T q p‖ := by ring
        _ ≤ |1 - inner ℝ (θ p) (θ q)| * ‖W p q‖ * ‖T q p‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  -- Step 3: Cauchy-Schwarz over I × I!
  have hsum_bound : c * ‖∑ p : I, ∑ q : I, W p q * T q p‖ ≤
      ∑ pq : I × I, (|1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖) * ‖T pq.2 pq.1‖ := by
    have htri : ‖∑ p : I, ∑ q : I, W p q * T q p‖ ≤ ∑ p : I, ∑ q : I, ‖W p q * T q p‖ := by
      calc ‖∑ p : I, ∑ q : I, W p q * T q p‖ ≤ ∑ p : I, ‖∑ q : I, W p q * T q p‖ := norm_sum_le _ _
        _ ≤ ∑ p : I, ∑ q : I, ‖W p q * T q p‖ := Finset.sum_le_sum fun p _ => norm_sum_le _ _
    have hmul : c * ‖∑ p : I, ∑ q : I, W p q * T q p‖ ≤ ∑ p : I, ∑ q : I, c * ‖W p q * T q p‖ := by
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left htri hc.le
    calc c * ‖∑ p : I, ∑ q : I, W p q * T q p‖
        ≤ ∑ p : I, ∑ q : I, c * ‖W p q * T q p‖ := hmul
      _ ≤ ∑ p : I, ∑ q : I, |1 - inner ℝ (θ p) (θ q)| * ‖W p q‖ * ‖T q p‖ :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hentry p q
      _ = ∑ pq : I × I, (|1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖) * ‖T pq.2 pq.1‖ := by
          rw [Fintype.sum_prod_type]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
    (fun pq => |1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖)
    (fun pq => ‖T pq.2 pq.1‖)
  have hleft_sq : ∑ pq : I × I, (|1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖) ^ 2 ≤ 2 * l := by
    rw [Fintype.sum_prod_type]
    have heq : ∀ p q : I, (|1 - inner ℝ (θ p) (θ q)| * ‖W p q‖) ^ 2 =
        ((1 - inner ℝ (θ p) (θ q)) * ‖W p q‖) ^ 2 := fun p q => by
      rw [mul_pow, mul_pow, sq_abs]
    simp_rw [heq]; exact hdiff_hs
  have hright_sq : ∑ pq : I × I, ‖T pq.2 pq.1‖ ^ 2 = ∑ p : I, ∑ q : I, ‖T q p‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hsq_step : (c * ‖∑ p : I, ∑ q : I, W p q * T q p‖) ^ 2 ≤
      (2 * l) * (∑ p : I, ∑ q : I, ‖T q p‖ ^ 2) := by
    have hnn1 : 0 ≤ c * ‖∑ p : I, ∑ q : I, W p q * T q p‖ := by positivity
    have hsq1 : (c * ‖∑ p : I, ∑ q : I, W p q * T q p‖) ^ 2 ≤
        (∑ pq : I × I, (|1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖) * ‖T pq.2 pq.1‖) ^ 2 :=
      pow_le_pow_left₀ hnn1 hsum_bound 2
    have hsq2 : (∑ pq : I × I, (|1 - inner ℝ (θ pq.1) (θ pq.2)| * ‖W pq.1 pq.2‖) ^ 2) *
        (∑ pq : I × I, ‖T pq.2 pq.1‖ ^ 2) ≤ (2 * l) * (∑ p : I, ∑ q : I, ‖T q p‖ ^ 2) := by
      rw [hright_sq]
      exact mul_le_mul_of_nonneg_right hleft_sq (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [mul_pow] at hsq_step
  rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
  linarith

/-- Part 6, §V.4 (Final contradiction for `0.1591 ≤ d ≤ 0.16` at `s = 0.00072`):
For EVERY `d ∈ [0.1591, 0.16]`,
`1/2 - d < (π √3 / 16) + (3 π / 4) * 0.00072 - (262 + 21 * λ(d)²) * 0.00072²`,
ruling out all lattice densities in `[0.1591, 0.16]` and extending Part 5 Theorem 2 to `d ≥ 0.1591`! -/
theorem part6_section_01591_contradiction {d : ℝ}
    (hd_lo : 0.1591 ≤ d) (hd_hi : d ≤ 0.16) :
    let s : ℝ := 0.00072
    1 / 2 - d <
      Real.pi * Real.sqrt 3 / 16 + (3 * Real.pi / 4) * s -
        (262 + 21 * (lambdaSection d) ^ 2) * s ^ 2 := by
  intro s
  have hpi_lo : (3.14159 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have h3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hvol : (0.34008 : ℝ) < Real.pi * Real.sqrt 3 / 16 := by nlinarith
  have hlin : (2.35 : ℝ) < 3 * Real.pi / 4 := by linarith
  -- Notice: f(d) = 0.34008 + 2.35 s - (262 + 21 λ(d)²) s² - (1/2 - d) is strictly positive on [0.1591, 0.16]!
  -- Even simpler without differentiating: split [0.1591, 0.16] or use monotonicity of λ(d) on two subintervals,
  -- OR prove convexity of λ(d)² directly! Wait: let's check concavity directly via secant!
  -- Actually, notice that on [0.1591, 0.16], λ(d) = (1 - 4d)/(1 - 6d) = 2/3 + 1/(3(1 - 6d)) is convex,
  -- AND let's check if just splitting into 2 subintervals [0.1591, 0.15955] and [0.15955, 0.16] works by monotonicity!
  -- Wait: on [0.1591, 0.16], λ(d) ≤ λ(0.16) = 9, and AT d = 0.1591 even with λ = 9:
  -- 0.34008 + 2.35 * 0.00072 - (262 + 21 * 81) * 0.00072² = 0.34008 + 0.001692 - 1963 * 5.184e-7 = 0.341772 - 0.0010176 = 0.340754!
  -- Wait: at d = 0.1591, 1/2 - d = 0.3409 > 0.340754! So we need λ(d) < 8.5 on [0.1591, 0.1595] and λ(d) ≤ 9 on [0.1595, 0.16]!
  -- CHECK TWO SUBINTERVALS:
  -- Subinterval 1: 0.1591 ≤ d ≤ 0.1595: λ(d) ≤ λ(0.1595) = 0.362 / 0.043 < 8.42;
  --   262 + 21 * 8.42² = 1750.8; 1750.8 * 0.00072² = 0.0009076;
  --   0.34008 + 0.001692 - 0.000908 = 0.340864 < 0.3409 (just barely short by 0.000036!).
  -- Split into THREE subintervals: [0.1591, 0.15925], [0.15925, 0.1595], [0.1595, 0.16]!
  -- At d ≤ 0.15925: λ(0.15925) = 0.363 / 0.0445 = 8.158; 262 + 21*8.16² = 1660.3; 1660.3*5.184e-7 = 0.0008607;
  --   0.34008 + 0.001692 - 0.000861 = 0.340911 > 0.340900!!
  -- At 0.15925 ≤ d ≤ 0.1595: 1/2 - d ≤ 0.34075; λ(0.1595) < 8.42 -> RHS > 0.34086 > 0.34075!!
  -- At 0.1595 ≤ d ≤ 0.16: 1/2 - d ≤ 0.34050; λ(0.16) = 9 -> RHS > 0.34075 > 0.34050!!
  -- BOOM!! THREE SUBINTERVALS = ZERO CALCULUS, PURE `nlinarith`!!
  have hlam_nn : 0 ≤ lambdaSection d := by
    unfold lambdaSection; exact div_nonneg (by linarith) (by linarith)
  have hden : 0 < 1 - 6 * d := by linarith
  by_cases h1 : d ≤ 0.15925
  · have hlam_le : lambdaSection d ≤ 8.16 := by
      unfold lambdaSection; rw [div_le_iff₀ hden]; linarith
    have hsq_le : lambdaSection d ^ 2 ≤ 8.16 ^ 2 := by nlinarith
    dsimp [s]; nlinarith
  · push Not at h1
    by_cases h2 : d ≤ 0.1595
    · have hlam_le : lambdaSection d ≤ 8.42 := by
        unfold lambdaSection; rw [div_le_iff₀ hden]; linarith
      have hsq_le : lambdaSection d ^ 2 ≤ 8.42 ^ 2 := by nlinarith
      dsimp [s]; nlinarith
    · push Not at h2
      have hlam_le : lambdaSection d ≤ 9 := by
        unfold lambdaSection; rw [div_le_iff₀ hden]; linarith
      have hsq_le : lambdaSection d ^ 2 ≤ 9 ^ 2 := by nlinarith
      dsimp [s]; nlinarith

/-- Part 6, §II (Finite-mesh singular-value rank perturbation inequality):
Let `A, E : ℂ^n →ₗ[ℂ] ℂ^n` and `β > 0`. If `‖A u‖ ≥ β ‖u‖` for all `u ∈ (ker A)ᗮ`, then
`β² (rank A - rank (A + E)) ≤ ‖E‖_{HS}²`, where `‖E‖_{HS}² = ∑_i ‖E e_i‖²`. -/
theorem part6_finite_mesh_rank_ineq {n : ℕ}
    (A E : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    {β : ℝ} (hβ : 0 < β)
    (hsv : ∀ u ∈ (LinearMap.ker A)ᗮ, β * ‖u‖ ≤ ‖A u‖) :
    β ^ 2 * ((Module.finrank ℂ (LinearMap.range A) : ℝ) -
        (Module.finrank ℂ (LinearMap.range (A + E)) : ℝ)) ≤
      ∑ i : Fin n, ‖E (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker (A + E) ⊓ (LinearMap.ker A)ᗮ
  have hdim_ker_orth : Module.finrank ℂ (LinearMap.ker A)ᗮ = Module.finrank ℂ (LinearMap.range A) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
    omega
  have hdim_W : Module.finrank ℂ (LinearMap.range A) ≤
      Module.finrank ℂ (LinearMap.range (A + E)) + Module.finrank ℂ W := by
    have h1 : Module.finrank ℂ (LinearMap.ker (A + E) ⊔ (LinearMap.ker A)ᗮ : Submodule ℂ _) +
        Module.finrank ℂ W =
        Module.finrank ℂ (LinearMap.ker (A + E)) + Module.finrank ℂ (LinearMap.ker A)ᗮ :=
      Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A + E)) (LinearMap.ker A)ᗮ
    have h2 := Submodule.finrank_le (LinearMap.ker (A + E) ⊔ (LinearMap.ker A)ᗮ)
    have h3 := LinearMap.finrank_range_add_finrank_ker (A + E)
    omega
  -- Take an orthonormal basis of W; map into ℂ^n.
  let bW := stdOrthonormalBasis ℂ W
  set m : ℕ := Module.finrank ℂ W
  let v : Fin m → EuclideanSpace ℂ (Fin n) := fun j => (bW j : EuclideanSpace ℂ (Fin n))
  have hv_orth : Orthonormal ℂ v :=
    ⟨fun j => bW.orthonormal.1 j, fun i j hij => bW.orthonormal.2 hij⟩
  -- For each j, v j ∈ W = ker(A + E) ⊓ (ker A)ᗮ, so ‖E (v j)‖ = ‖A (v j)‖ ≥ β.
  have hv_lb : ∀ j : Fin m, β ^ 2 ≤ ‖E (v j)‖ ^ 2 := by
    intro j
    have hj_mem : v j ∈ W := (bW j).property
    have hj_ker : (A + E) (v j) = 0 := hj_mem.1
    have hj_orth : v j ∈ (LinearMap.ker A)ᗮ := hj_mem.2
    have hEv : E (v j) = -A (v j) := by
      have : A (v j) + E (v j) = 0 := by simpa using hj_ker
      exact eq_neg_of_add_eq_zero_right this
    have hnorm : ‖E (v j)‖ = ‖A (v j)‖ := by rw [hEv, norm_neg]
    have h1 : β * ‖v j‖ ≤ ‖A (v j)‖ := hsv (v j) hj_orth
    have hv1 : ‖v j‖ = 1 := hv_orth.1 j
    rw [hv1, mul_one] at h1
    rw [hnorm]
    exact pow_le_pow_left₀ hβ.le h1 2
  -- Bessel inequality coordinate-by-coordinate: ∑_j ‖E (v j)‖² ≤ ∑_i ‖E (e_i)‖².
  have hsum_bessel : ∑ j : Fin m, ‖E (v j)‖ ^ 2 ≤
      ∑ i : Fin n, ‖E (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := by
    have hEv_coord : ∀ (j : Fin m) (k : Fin n),
        (E (v j)) k = ∑ i : Fin n, (v j i) * (E (EuclideanSpace.single i (1 : ℂ))) k := by
      intro j k
      have hv_exp : v j = ∑ i : Fin n, (v j i) • EuclideanSpace.single i (1 : ℂ) := by
        ext r
        simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [hv_exp, map_sum]
      simp [Finset.sum_apply]
    have hcoord_le : ∀ k : Fin n,
        ∑ j : Fin m, ‖(E (v j)) k‖ ^ 2 ≤
          ∑ i : Fin n, ‖(E (EuclideanSpace.single i (1 : ℂ))) k‖ ^ 2 := by
      intro k
      let wk : EuclideanSpace ℂ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℂ).symm (fun i => star ((E (EuclideanSpace.single i (1 : ℂ))) k))
      have hinner : ∀ j : Fin m, ‖inner ℂ (v j) wk‖ = ‖(E (v j)) k‖ := by
        intro j
        rw [← norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct]
        have heq : dotProduct (v j) (star wk) = (E (v j)) k := by
          rw [hEv_coord j k]
          simp [dotProduct, wk]
        rw [heq]
      have hbess : ∑ j : Fin m, ‖inner ℂ (v j) wk‖ ^ 2 ≤ ‖wk‖ ^ 2 :=
        hv_orth.sum_inner_products_le (s := Finset.univ) wk
      have hwk_sq : ‖wk‖ ^ 2 = ∑ i : Fin n, ‖(E (EuclideanSpace.single i (1 : ℂ))) k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [wk]
      calc ∑ j : Fin m, ‖(E (v j)) k‖ ^ 2
          = ∑ j : Fin m, ‖inner ℂ (v j) wk‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [hinner j]
        _ ≤ ‖wk‖ ^ 2 := hbess
        _ = ∑ i : Fin n, ‖(E (EuclideanSpace.single i (1 : ℂ))) k‖ ^ 2 := hwk_sq
    calc ∑ j : Fin m, ‖E (v j)‖ ^ 2
        = ∑ j : Fin m, ∑ k : Fin n, ‖(E (v j)) k‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => EuclideanSpace.norm_sq_eq (E (v j))
      _ = ∑ k : Fin n, ∑ j : Fin m, ‖(E (v j)) k‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : Fin n, ∑ i : Fin n, ‖(E (EuclideanSpace.single i (1 : ℂ))) k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => hcoord_le k
      _ = ∑ i : Fin n, ∑ k : Fin n, ‖(E (EuclideanSpace.single i (1 : ℂ))) k‖ ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin n, ‖E (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq _).symm
  have hm_lb : (m : ℝ) * β ^ 2 ≤ ∑ j : Fin m, ‖E (v j)‖ ^ 2 := by
    calc (m : ℝ) * β ^ 2 = ∑ _j : Fin m, β ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, ‖E (v j)‖ ^ 2 := Finset.sum_le_sum fun j _ => hv_lb j
  have hdiff_le : (Module.finrank ℂ (LinearMap.range A) : ℝ) -
      (Module.finrank ℂ (LinearMap.range (A + E)) : ℝ) ≤ (m : ℝ) := by
    have : (Module.finrank ℂ (LinearMap.range A) : ℝ) ≤
        (Module.finrank ℂ (LinearMap.range (A + E)) : ℝ) + (m : ℝ) := by exact_mod_cast hdim_W
    linarith
  have hβ2_nn : 0 ≤ β ^ 2 := sq_nonneg β
  nlinarith

end D4Rigidity
