-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Part 5: A General Sampling Trace Bound and Section Recognition Above Density `1/2 - π√3/16`

Formalizes the analytic and algebraic core of Part 5 (Section 7, Theorems 1–2):
- Section I.1: Exact quadratic form identity and positive-semidefiniteness characterization for
  the rank-one sampling matrix `A_ξ = ρ I_m - d · 1 1^*`: PSD iff `m * d ≤ ρ`
  (`part5_rank_one_quad_form`, `part5_rank_one_psd_iff`).
- Section I.2: Explicit Moore-Penrose pseudoinverse `A_ξ^+` and exact trace formula
  `tr(A_ξ^+ A_ξ) = m - 1_{m d = ρ}` (`part5_rank_one_pseudoinverse_trace`), one-site bound
  `0 ≤ U ≤ 1` (`part5_one_site_eval_le_one`), and the general `ℝ^k` trace bound & integrality
  theorem `part5_theorem1_integrality` (Theorem 1).
- Section II: Three-dimensional section recognition above `1/2 - π√3/16`:
  - `1/8 < 1/2 - π√3/16 < 1/6` forcing `1 / (2d) ∈ {1, 2, 3}` (`part5_section_threshold_integers`);
  - `d = 1/6` analysis: `1/9 ≤ t < 0.51`, `8 / (27 √t) ≤ 1 - t` with equality iff `t = 1/9`,
    two-lifts squared area `(3/4)² · 9tc ≤ (3/2)√t < 25/16`, boundary-case squared area `3/2 < 25/16`
    (`part5_section_d_sixth_bounds`);
  - `3m`-translate periodic section reduction (`part5_periodic_section_3m_covolume`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex MeasureTheory

/-! ## Section I.1: Rank-one sampling matrix quadratic form and PSD criterion -/

/-- Part 5, §I.1: Quadratic form identity for `A = ρ I - d · 1 1^*`:
`h^* A h = ρ ∑ |h_p|² - d |∑ h_p|²`. -/
theorem part5_rank_one_quad_form {I : Type*} [Fintype I] [DecidableEq I]
    (ρ d : ℝ) (h : I → ℂ) :
    (∑ p : I, ∑ q : I, star (h p) * rankOneSamplingMatrix ρ d I p q * h q).re =
      ρ * (∑ p : I, ‖h p‖ ^ 2) - d * ‖∑ p : I, h p‖ ^ 2 := by
  have hexp : ∑ p : I, ∑ q : I, star (h p) * rankOneSamplingMatrix ρ d I p q * h q =
      (ρ : ℂ) * (∑ p : I, star (h p) * h p) - (d : ℂ) * ((star (∑ p : I, h p)) * (∑ q : I, h q)) := by
    unfold rankOneSamplingMatrix
    have hsplit : ∀ p : I, ∑ q : I, star (h p) * ((if p = q then (ρ : ℂ) else 0) - (d : ℂ)) * h q =
        (ρ : ℂ) * (star (h p) * h p) - (d : ℂ) * (star (h p) * ∑ q : I, h q) := by
      intro p
      have hterm : ∀ q : I, star (h p) * ((if p = q then (ρ : ℂ) else 0) - (d : ℂ)) * h q =
          (if p = q then (ρ : ℂ) * (star (h p) * h p) else 0) - (d : ℂ) * (star (h p) * h q) := by
        intro q; split_ifs with hpq
        · subst hpq; ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, star_sum]
  rw [hexp, Complex.sub_re]
  have hstar_mul : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 ∧ (star z * z).im = 0 := by
    intro z
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at hns
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im]
    exact ⟨by nlinarith, by ring⟩
  have hsum_re : (∑ p : I, star (h p) * h p).re = ∑ p : I, ‖h p‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => (hstar_mul (h p)).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hsum_re, (hstar_mul _).1]

/-- Part 5, §I.1: `A = ρ I_m - d · 1 1^*` (`ρ > 0`, `d ≥ 0`) is positive semidefinite
if and only if `|I| * d ≤ ρ`. -/
theorem part5_rank_one_psd_iff {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    (∀ h : I → ℂ, 0 ≤ (∑ p : I, ∑ q : I, star (h p) * rankOneSamplingMatrix ρ d I p q * h q).re) ↔
      (Fintype.card I : ℝ) * d ≤ ρ := by
  constructor
  · intro hpsd
    by_cases hI : Fintype.card I = 0
    · rw [hI, Nat.cast_zero, zero_mul]; exact hρ.le
    · have h := hpsd (fun _ => 1)
      rw [part5_rank_one_quad_form] at h
      simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Complex.norm_natCast] at h
      have hm_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
      nlinarith
  · intro hle h
    rw [part5_rank_one_quad_form]
    -- Cauchy-Schwarz: ‖∑ h_p‖² ≤ |I| * ∑ ‖h_p‖²!
    have hcs : ‖∑ p : I, h p‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ p : I, ‖h p‖ ^ 2 := by
      have h1 : ‖∑ p : I, h p‖ ≤ ∑ p : I, ‖h p‖ := norm_sum_le _ _
      have h2 : (∑ p : I, ‖h p‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ p : I, ‖h p‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
          (fun _ => (1 : ℝ)) (fun p => ‖h p‖)
        simpa using h
      have hnn : 0 ≤ ‖∑ p : I, h p‖ := norm_nonneg _
      nlinarith
    have hsum_nn : 0 ≤ ∑ p : I, ‖h p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    nlinarith

/-! ## Section I.2: Explicit pseudoinverse and trace identity `tr(A⁺ A) = m - 1_{md = ρ}` -/

/-- Part 5, §I.2: Exact product `A⁺ A` and trace formula for the rank-one sampling matrix:
`tr(A_ξ^+ A_ξ) = |I| - 1_{|I| d = ρ}` (valid for both empty and nonempty fibers). -/
theorem part5_rank_one_pseudoinverse_trace {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) :
    (rankOnePseudoinverse ρ d I * rankOneSamplingMatrix ρ d I).trace =
      ((Fintype.card I : ℝ) - (if (Fintype.card I : ℝ) * d = ρ then 1 else 0) : ℝ) := by
  set m : ℝ := (Fintype.card I : ℝ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  by_cases hcrit : m * d = ρ
  · -- Singular case: m * d = ρ, so m ≠ 0 (since ρ > 0) and A⁺ A = I - (1/m) 1 1^*!
    have hm_ne_r : m ≠ 0 := by intro hm0; rw [hm0, zero_mul] at hcrit; linarith
    have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_ne_r
    have hinv_eq : rankOnePseudoinverse ρ d I =
        fun p q => ((1 / ρ : ℝ) : ℂ) * ((if p = q then (1 : ℂ) else 0) - ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ)) := by
      unfold rankOnePseudoinverse
      exact ite_eq_left_iff.mpr (fun h => absurd hcrit h)
    have hprod : ∀ p : I,
        (rankOnePseudoinverse ρ d I * rankOneSamplingMatrix ρ d I) p p =
          (1 : ℂ) - ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ) := by
      intro p
      rw [Matrix.mul_apply, hinv_eq]
      have hterm_eq : ∀ r : I,
          ((1 / ρ : ℝ) : ℂ) * ((if p = r then (1 : ℂ) else 0) - ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ)) *
            rankOneSamplingMatrix ρ d I r p =
          ((1 / ρ : ℝ) : ℂ) * (
            (if r = p then (ρ : ℂ) - (d : ℂ) - ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ) * (ρ : ℂ) else 0) +
            ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ) * (d : ℂ)) := by
        intro r
        have hmat : rankOneSamplingMatrix ρ d I r p =
            (if r = p then (ρ : ℂ) else 0) - (d : ℂ) := rfl
        rw [hmat]
        by_cases hrp : r = p
        · subst hrp; simp; ring
        · have hpr : p ≠ r := Ne.symm hrp
          simp [hrp, hpr]; ring
      simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have hmd : (Fintype.card I : ℂ) * (d : ℂ) = (ρ : ℂ) := by exact_mod_cast hcrit
      have hm_ne' : (Fintype.card I : ℂ) ≠ 0 := by simpa [m] using hm_ne
      have hd_eq : (d : ℂ) = (ρ : ℂ) / (Fintype.card I : ℂ) := by
        rw [eq_div_iff hm_ne', mul_comm]; exact hmd
      push_cast
      rw [hd_eq]
      field_simp [hρ_ne, hm_ne']
      ring
    simp only [Matrix.trace, Matrix.diag_apply, hprod, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcrit, ite_true]
    have hm_ne' : (Fintype.card I : ℂ) ≠ 0 := by simpa [m] using hm_ne
    push_cast
    field_simp [hm_ne']
    simp [m]
  · -- Nonsingular case: m * d ≠ ρ, so A⁺ A = I!
    have hden_ne : ((ρ - m * d : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hcrit))
    set c : ℂ := ((d / (ρ * (ρ - (Fintype.card I : ℝ) * d)) : ℝ) : ℂ)
    have hinv_eq : rankOnePseudoinverse ρ d I =
        fun p q => ((1 / ρ : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 0) + c := by
      unfold rankOnePseudoinverse
      exact ite_eq_right_iff.mpr (fun h => absurd h hcrit)
    have hprod : ∀ p : I,
        (rankOnePseudoinverse ρ d I * rankOneSamplingMatrix ρ d I) p p = 1 := by
      intro p
      rw [Matrix.mul_apply, hinv_eq]
      have hterm_eq : ∀ r : I,
          (((1 / ρ : ℝ) : ℂ) * (if p = r then (1 : ℂ) else 0) + c) *
            rankOneSamplingMatrix ρ d I r p =
          (if r = p then (1 : ℂ) - ((d / ρ : ℝ) : ℂ) + c * (ρ : ℂ) else 0) - c * (d : ℂ) := by
        intro r
        have hmat : rankOneSamplingMatrix ρ d I r p =
            (if r = p then (ρ : ℂ) else 0) - (d : ℂ) := rfl
        rw [hmat]
        by_cases hrp : r = p
        · subst hrp
          simp only [ite_true, mul_one]
          push_cast
          field_simp [hρ_ne]
          ring
        · have hpr : p ≠ r := Ne.symm hrp
          simp only [hrp, hpr, ite_false, mul_zero, zero_add, zero_sub]
          ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      dsimp [c]
      push_cast
      have hden_ne' : (ρ : ℂ) - (Fintype.card I : ℂ) * (d : ℂ) ≠ 0 := by
        simpa [m] using hden_ne
      have hden_ne'' : (ρ : ℂ) - (d : ℂ) * (Fintype.card I : ℂ) ≠ 0 := by
        simpa [mul_comm] using hden_ne'
      field_simp [hρ_ne, hden_ne', hden_ne'']
      ring
    simp only [Matrix.trace, Matrix.diag_apply, hprod, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hcrit, ite_false, sub_zero]
    rfl

/-- Part 5, §I.2: One-site evaluation bound `0 ≤ U` and `U² ≤ U` implies `0 ≤ U ≤ 1`. -/
theorem part5_one_site_eval_le_one {U : ℝ} (hU0 : 0 ≤ U) (hUsq : U ^ 2 ≤ U) :
    0 ≤ U ∧ U ≤ 1 := by
  exact ⟨hU0, by nlinarith⟩

/-- Part 5, Theorem 1 (General `ℝ^k` trace bound and integrality):
If `m : X → ℕ` is measurable on a finite-measure fundamental cell `(C, μ)` with
`∫ ξ in C, (m ξ : ℝ) ∂μ = volB` and
`∫ ξ in C, ((m ξ : ℝ) - (if (m ξ : ℝ) * d = ρ then 1 else 0)) ∂μ ≤ ρ - d`,
then `ρ - d ≥ volB - μ.real {ξ ∈ C | (m ξ : ℝ) * d = ρ}`.
In particular, if `d > ρ - volB` (and `ρ, d > 0`), then `ρ / d` is a positive integer! -/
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
  set S : Set X := {ξ | (m ξ : ℝ) * d = ρ}
  have hS_fin : μ (C ∩ S) ≠ ⊤ := ne_top_of_le_ne_top hC_fin (measure_mono Set.inter_subset_left)
  have hind_int : IntegrableOn (Set.indicator S (fun _ => (1 : ℝ))) C μ := by
    rw [IntegrableOn, integrable_indicator_iff hcrit_meas]
    have : IsFiniteMeasure (μ.restrict C) := ⟨by simpa using lt_top_iff_ne_top.mpr hC_fin⟩
    exact (integrable_const (1 : ℝ)).integrableOn
  have hind_val : ∫ ξ in C, Set.indicator S (fun _ => (1 : ℝ)) ξ ∂μ = (μ (C ∩ S)).toReal := by
    rw [setIntegral_indicator hcrit_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
  have hdiff : ∫ ξ in C, ((m ξ : ℝ) - Set.indicator S (fun _ => (1 : ℝ)) ξ) ∂μ =
      volB - (μ (C ∩ S)).toReal := by
    rw [integral_sub hm_int hind_int, hvolB, hind_val]
  have hbound : volB - (μ (C ∩ S)).toReal ≤ ρ - d := by linarith
  refine ⟨hbound, ?_⟩
  intro hd_gt
  have hpos_meas : 0 < (μ (C ∩ S)).toReal := by linarith
  have hne : (C ∩ S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty, ENNReal.toReal_zero] at hpos_meas
    linarith
  rcases hne with ⟨ξ, _, hξS⟩
  have hmd : (m ξ : ℝ) * d = ρ := hξS
  have hm_pos : 0 < m ξ := by
    by_contra h0
    have hm0 : m ξ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, Nat.cast_zero, zero_mul] at hmd
    linarith
  exact ⟨m ξ, hm_pos, by rw [div_eq_iff hd.ne']; exact hmd.symm⟩

/-! ## Section II: Three-dimensional section above `1/2 - π√3 / 16` -/

/-- Part 5, §II: `1/8 < 1/2 - π√3/16 < 1/6`. Consequently, any density `d > 1/2 - π√3/16`
with `1 / (2d) = n ∈ ℕ` (`n ≥ 1`) must have `n ∈ {1, 2, 3}` (covolume `2, 4`, or `6`). -/
theorem part5_section_threshold_integers {d : ℝ} {n : ℕ}
    (hd_pos : 0 < d) (hd_gt : 1 / 2 - Real.pi * Real.sqrt 3 / 16 < d)
    (hn : 1 ≤ n) (hint : (1 / 2) / d = (n : ℝ)) :
    (1 / 8 : ℝ) < 1 / 2 - Real.pi * Real.sqrt 3 / 16 ∧
    1 / 2 - Real.pi * Real.sqrt 3 / 16 < 1 / 6 ∧
    (n = 1 ∨ n = 2 ∨ n = 3) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h3_hi : Real.sqrt 3 < 1.7321 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hlo : (1 / 8 : ℝ) < 1 / 2 - Real.pi * Real.sqrt 3 / 16 := by nlinarith
  have hhi : 1 / 2 - Real.pi * Real.sqrt 3 / 16 < 1 / 6 := by nlinarith
  refine ⟨hlo, hhi, ?_⟩
  have hnd : (n : ℝ) * d = 1 / 2 := by
    have := (div_eq_iff hd_pos.ne').mp hint; linarith
  have hn_lt : (n : ℝ) < 4 := by nlinarith
  have hn_nat : n < 4 := by exact_mod_cast hn_lt
  omega

/-- Part 5, §II.1–2 (`d = 1/6` section analysis):
For `1/9 ≤ t` and `t³ ≤ 32 / 243`, we have `t < 0.51`, `8 / (27 √t) ≤ 1 - t` with equality iff
`t = 1/9`; moreover:
- In the two-lifts case (`c ≤ 8 / (27 √t)`), the squared area `(3/4)² · 9 t c ≤ (3/2) √t < 25/16`.
- In the boundary case (`t = 1/9`, `c = 8/9`), the perpendicular constant labels have squared
  area `(3/4) * (9 * (1/9)) * ((3/4) * (3 * (8/9))) = 3/2 < 25/16`. -/
theorem part5_section_d_sixth_bounds {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (ht3 : t ^ 3 ≤ 32 / 243)
    (hc_le : c ≤ 8 / (27 * Real.sqrt t)) :
    t < 0.51 ∧
    8 / (27 * Real.sqrt t) ≤ 1 - t ∧
    (8 / (27 * Real.sqrt t) = 1 - t → t = 1 / 9) ∧
    (3 / 4 : ℝ) ^ 2 * (9 * t * c) ≤ (3 / 2) * Real.sqrt t ∧
    (3 / 2 : ℝ) * Real.sqrt t < 25 / 16 ∧
    ((3 / 4 : ℝ) * (9 * (1 / 9)) * ((3 / 4) * (3 * (8 / 9))) = 3 / 2) := by
  have ht_pos : 0 < t := by linarith
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
  have ht_lt : t < 0.51 := by
    by_contra hge; push Not at hge
    have hcube : (0.51 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    norm_num at hcube; linarith
  -- Key factorization: 729 t (1 - t)^2 - 64 = (9t - 1) * (81 t^2 - 153 t + 64) ≥ 0 on [1/9, 0.51]!
  have hquad_pos : 0 < 81 * t ^ 2 - 153 * t + 64 := by
    -- Vertex at t = 17/18 > 0.51, and at t = 0.51 value is 81*(0.51)^2 - 153*(0.51) + 64 > 7 > 0!
    nlinarith
  have hfact : 729 * t * (1 - t) ^ 2 - 64 = (9 * t - 1) * (81 * t ^ 2 - 153 * t + 64) := by ring
  have h729_ge : 64 ≤ 729 * t * (1 - t) ^ 2 := by nlinarith
  have h8_le : 8 / (27 * Real.sqrt t) ≤ 1 - t := by
    rw [div_le_iff₀ (by positivity)]
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have hsq : (8 : ℝ) ^ 2 ≤ ((1 - t) * (27 * Real.sqrt t)) ^ 2 := by
      have heq : ((1 - t) * (27 * Real.sqrt t)) ^ 2 = 729 * t * (1 - t) ^ 2 := by
        calc ((1 - t) * (27 * Real.sqrt t)) ^ 2 = 729 * Real.sqrt t ^ 2 * (1 - t) ^ 2 := by ring
          _ = 729 * t * (1 - t) ^ 2 := by rw [hst_sq]
      rw [heq]; linarith
    nlinarith [mul_nonneg h1t_nn (by positivity : (0 : ℝ) ≤ 27 * Real.sqrt t)]
  have heq_case : 8 / (27 * Real.sqrt t) = 1 - t → t = 1 / 9 := by
    intro heq
    have hmul : 8 = (1 - t) * (27 * Real.sqrt t) := by
      have := (div_eq_iff (by positivity : (27 * Real.sqrt t) ≠ 0)).mp heq; exact this
    have hsq : (8 : ℝ) ^ 2 = 729 * t * (1 - t) ^ 2 := by
      have := congrArg (fun x => x ^ 2) hmul
      calc (8 : ℝ) ^ 2 = ((1 - t) * (27 * Real.sqrt t)) ^ 2 := this
        _ = 729 * Real.sqrt t ^ 2 * (1 - t) ^ 2 := by ring
        _ = 729 * t * (1 - t) ^ 2 := by rw [hst_sq]
    have hzero : (9 * t - 1) * (81 * t ^ 2 - 153 * t + 64) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith
    · linarith
  have harea_le : (3 / 4 : ℝ) ^ 2 * (9 * t * c) ≤ (3 / 2) * Real.sqrt t := by
    have hmul : (3 / 4 : ℝ) ^ 2 * (9 * t * c) ≤ (3 / 4 : ℝ) ^ 2 * (9 * t * (8 / (27 * Real.sqrt t))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc_le (by positivity)
    have hrhs : (3 / 4 : ℝ) ^ 2 * (9 * t * (8 / (27 * Real.sqrt t))) = (3 / 2) * Real.sqrt t := by
      have hne : Real.sqrt t ≠ 0 := hst_pos.ne'
      field_simp [hne]
      rw [hst_sq]; ring
    linarith
  have harea_lt : (3 / 2 : ℝ) * Real.sqrt t < 25 / 16 := by
    have hst_lt : Real.sqrt t < 0.72 := by nlinarith [hst_sq, hst_pos]
    linarith
  exact ⟨ht_lt, h8_le, heq_case, harea_le, harea_lt, by norm_num⟩

/-- Part 5, §II.2 (Periodic section of `3m` translates): covolume `≤ 6m` with an order-`m`
subgroup coset yields a lattice translate of covolume `≤ 6`. -/
theorem part5_periodic_section_3m_covolume {m : ℕ} (hm : 0 < m) {V : ℝ}
    (hV : V ≤ 6 * (m : ℝ)) : V / (m : ℝ) ≤ 6 := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm']
  exact hV

/-- Part 5, §I.2 (Fiber pseudoinverse quadratic form evaluation):
For any finite fiber `I`, `ρ > 0`, `0 ≤ d`, `|I| * d ≤ ρ`, and any unit-phase vector `e : I → ℂ`
(`∀ p, ‖e p‖ = 1`), the fiber quadratic form `e^* A_ξ^+ e` is real and nonnegative, and in the
critical case `|I| * d = ρ` satisfies `0 ≤ d * (e^* A_ξ^+ e).re ≤ 1`. -/
theorem part5_rank_one_pseudoinverse_eval {I : Type*} [Fintype I] [DecidableEq I]
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hmd : (Fintype.card I : ℝ) * d ≤ ρ)
    (e : I → ℂ) (he : ∀ p : I, ‖e p‖ = 1) :
    0 ≤ (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re ∧
      ((Fintype.card I : ℝ) * d = ρ →
        d * (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re ≤ 1) := by
  set m : ℝ := (Fintype.card I : ℝ)
  have hstar_mul : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at hns
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; nlinarith
  have hsum_e : ∑ p : I, ‖e p‖ ^ 2 = m := by
    simp [he, m]
  have hcs : ‖∑ p : I, e p‖ ^ 2 ≤ m ^ 2 := by
    have h1 : ‖∑ p : I, e p‖ ≤ ∑ p : I, ‖e p‖ := norm_sum_le _ _
    have h2 : ∑ p : I, ‖e p‖ = m := by simp [he, m]
    have hnn : 0 ≤ ‖∑ p : I, e p‖ := norm_nonneg _
    nlinarith
  by_cases hcrit : m * d = ρ
  · have hm_pos : 0 < m := by
      by_contra hle; push Not at hle
      have hm0 : m = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [hm0, zero_mul] at hcrit; linarith
    have hinv_eq : rankOnePseudoinverse ρ d I =
        fun p q => ((1 / ρ : ℝ) : ℂ) * ((if p = q then (1 : ℂ) else 0) - ((1 / m : ℝ) : ℂ)) := by
      unfold rankOnePseudoinverse
      exact ite_eq_left_iff.mpr (fun h => absurd hcrit h)
    have hexp : ∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q =
        ((1 / ρ : ℝ) : ℂ) * (∑ p : I, star (e p) * e p) -
        ((1 / (ρ * m) : ℝ) : ℂ) * (star (∑ p : I, e p) * ∑ q : I, e q) := by
      rw [hinv_eq]
      have hsplit : ∀ p : I, ∑ q : I,
          star (e p) * (((1 / ρ : ℝ) : ℂ) * ((if p = q then (1 : ℂ) else 0) - ((1 / m : ℝ) : ℂ))) * e q =
          ((1 / ρ : ℝ) : ℂ) * (star (e p) * e p) -
          ((1 / (ρ * m) : ℝ) : ℂ) * (star (e p) * ∑ q : I, e q) := by
        intro p
        have ht : ∀ q : I,
            star (e p) * (((1 / ρ : ℝ) : ℂ) * ((if p = q then (1 : ℂ) else 0) - ((1 / m : ℝ) : ℂ))) * e q =
            (if p = q then ((1 / ρ : ℝ) : ℂ) * (star (e p) * e p) else 0) -
            ((1 / (ρ * m) : ℝ) : ℂ) * (star (e p) * e q) := by
          intro q; split_ifs with hpq
          · subst hpq; push_cast; ring
          · push_cast; ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, star_sum]
    have hval : (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re =
        m / ρ - ‖∑ p : I, e p‖ ^ 2 / (ρ * m) := by
      rw [hexp, Complex.sub_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, hstar_mul, hsum_e]
      ring
    rw [hval]
    have hρm : 0 < ρ * m := mul_pos hρ hm_pos
    have hnn : 0 ≤ m / ρ - ‖∑ p : I, e p‖ ^ 2 / (ρ * m) := by
      rw [sub_nonneg, div_le_div_iff₀ hρm hρ]
      nlinarith
    refine ⟨hnn, fun _ => ?_⟩
    have hle1 : d * (m / ρ - ‖∑ p : I, e p‖ ^ 2 / (ρ * m)) ≤ d * (m / ρ) := by
      have : 0 ≤ ‖∑ p : I, e p‖ ^ 2 / (ρ * m) := div_nonneg (sq_nonneg _) hρm.le
      nlinarith
    have hdm : d * (m / ρ) = 1 := by
      rw [mul_div_assoc', div_eq_one_iff_eq hρ.ne']; linarith
    linarith
  · have hlt : m * d < ρ := lt_of_le_of_ne hmd hcrit
    have hden_pos : 0 < ρ * (ρ - m * d) := mul_pos hρ (by linarith)
    have hinv_eq : rankOnePseudoinverse ρ d I =
        fun p q => ((1 / ρ : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 0) +
          ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ) := by
      unfold rankOnePseudoinverse
      exact ite_eq_right_iff.mpr (fun h => absurd h hcrit)
    have hexp : ∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q =
        ((1 / ρ : ℝ) : ℂ) * (∑ p : I, star (e p) * e p) +
        ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ) * (star (∑ p : I, e p) * ∑ q : I, e q) := by
      rw [hinv_eq]
      have hsplit : ∀ p : I, ∑ q : I,
          star (e p) * (((1 / ρ : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 0) +
            ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ)) * e q =
          ((1 / ρ : ℝ) : ℂ) * (star (e p) * e p) +
          ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ) * (star (e p) * ∑ q : I, e q) := by
        intro p
        have ht : ∀ q : I,
            star (e p) * (((1 / ρ : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 0) +
              ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ)) * e q =
            (if p = q then ((1 / ρ : ℝ) : ℂ) * (star (e p) * e p) else 0) +
            ((d / (ρ * (ρ - m * d)) : ℝ) : ℂ) * (star (e p) * e q) := by
          intro q; split_ifs with hpq
          · subst hpq; ring
          · ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, star_sum]
    have hval : (∑ p : I, ∑ q : I, star (e p) * rankOnePseudoinverse ρ d I p q * e q).re =
        m / ρ + d / (ρ * (ρ - m * d)) * ‖∑ p : I, e p‖ ^ 2 := by
      rw [hexp, Complex.add_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, hstar_mul, hsum_e]
      ring
    rw [hval]
    refine ⟨by positivity, fun h => absurd h hcrit⟩

end D4Rigidity
