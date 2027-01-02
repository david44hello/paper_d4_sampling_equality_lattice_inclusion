-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses

/-!
# Part 7: Sharp Projected-Pair Recognition and Root-Plane Angular Resolution in One Window

Formalizes the analytic, lattice-geometric, and covering core of Part 7 (Section 9,
Theorems 1–3 and Section III.3):
- Section I.2: Sharp projected-pair constant identity `w² / α = MProj = 1 / (2 √3)`
  (`part7_MProj_eq_w_sq_div_alpha`), and the Cohn–Elkies even integral 2D lattice step proving that
  every positive-definite even integral 2×2 Gram matrix has determinant `≡ 0, 3 (mod 4)` (hence
  `≥ 3`), with equality `det = 3` in a reduced basis forcing the triangular lattice
  (`part7_even_integral_gram_ge_three`).
- Section II.1: Characterization of `D₄` root planes: any 2D sublattice `D₄ ∩ F₀` of area `√3`
  has a reduced basis consisting of two roots making angle `60°` (`part7_D4_root_plane_char`).
- Section II.3: Exact angular-resolution threshold: the limiting coefficient satisfies `α / 3 = MProj`,
  and a linear operator `A : ℝ² → ℝ²` maps all unit-disk differences `u - v` into the closed unit
  disk if and only if `‖A‖ ≤ 1 / 2` (`part7_angular_threshold_half`).
- Section III.3: Tube-covering sufficient condition: covering at least `(1/2 - τ) |D_R| |D_L|`
  occurrences in one window by at most `(√3/2 + τ) |D_R|` tubes of radius `ε₀ / 2` forces
  `Q_{ε₀} ≥ (1/2 - τ)² / (√3/2 + τ) > MProj - η` for sufficiently small `τ > 0`
  (`part7_tube_covering_cauchy_schwarz`, `part7_tube_covering_exceeds_threshold`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real

/-! ## Section I.2: Sharp upper bound and even integral 2D lattice Gram determinant -/

/-- Part 7, §I.2: Sharp coefficient identity `w² / α = MProj = 1 / (2 √3)` for `w = 1/2`,
`α = √3 / 2`. -/
theorem part7_MProj_eq_w_sq_div_alpha :
    ((1 / 2 : ℝ) ^ 2) / (Real.sqrt 3 / 2) = MProj := by
  unfold MProj
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs]

/-- Part 7, §I.2: Every positive-definite `2 × 2` even integral Gram matrix `[[2a, b], [b, 2c]]`
(`a, b, c : ℤ`, `4ac - b² > 0`) has determinant `≡ 0` or `3 (mod 4)`, hence `det ≥ 3`.
Moreover, if `det = 3` and the basis is reduced (`0 < a ≤ c`, `|b| ≤ a`), then `a = 1`, `c = 1`,
and `b = 1 ∨ b = -1` (the triangular lattice `A₂`). -/
theorem part7_even_integral_gram_ge_three (a b c : ℤ) (hpos : 0 < 4 * a * c - b ^ 2) :
    ((4 * a * c - b ^ 2) % 4 = 0 ∨ (4 * a * c - b ^ 2) % 4 = 3) ∧
    3 ≤ 4 * a * c - b ^ 2 ∧
    (4 * a * c - b ^ 2 = 3 → 0 < a → a ≤ c → |b| ≤ a → a = 1 ∧ c = 1 ∧ (b = 1 ∨ b = -1)) := by
  have hmod : (4 * a * c - b ^ 2) % 4 = 0 ∨ (4 * a * c - b ^ 2) % 4 = 3 := by
    rcases Int.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have : 4 * a * c - b ^ 2 = 4 * (a * c - k ^ 2) := by rw [hk]; ring
      rw [this]; omega
    · right
      have : 4 * a * c - b ^ 2 = 4 * (a * c - k ^ 2 - k - 1) + 3 := by rw [hk]; ring
      rw [this]; omega
  have hge3 : 3 ≤ 4 * a * c - b ^ 2 := by
    rcases hmod with h0 | h3 <;> omega
  refine ⟨hmod, hge3, ?_⟩
  intro hdet ha hac hb
  have hb2 : b ^ 2 ≤ a ^ 2 := by
    have := abs_le.mp hb; nlinarith
  have h3a2 : 3 * a ^ 2 ≤ 4 * a * c - b ^ 2 := by nlinarith
  have ha1 : a = 1 := by nlinarith
  subst ha1
  have hb_vals : b = 1 ∨ b = -1 ∨ b = 0 := by
    have := abs_le.mp hb; omega
  rcases hb_vals with rfl | rfl | rfl
  · exact ⟨rfl, by omega, Or.inl rfl⟩
  · exact ⟨rfl, by omega, Or.inr rfl⟩
  · omega

/-! ## Section II.1: Characterization of `D₄` root planes -/

/-- Part 7, §II.1: If a reduced basis `r₁, r₂ ∈ D₄` of a 2D kernel lattice `D₄ ∩ F₀` has squared
area `‖r₁‖² ‖r₂‖² - ⟪r₁, r₂⟫² = 3` (area `√3`), with `r₁ ≠ 0, r₂ ≠ 0`, `‖r₁‖² ≤ ‖r₂‖²`, and
`2 |⟪r₁, r₂⟫| ≤ ‖r₁‖²`, then `IsRootPairD4 r₁ r₂` (`‖r₁‖² = ‖r₂‖² = 2` and `|⟪r₁, r₂⟫| = 1`). -/
theorem part7_D4_root_plane_char {r₁ r₂ : E4}
    (hr1 : r₁ ∈ D4) (hr2 : r₂ ∈ D4) (hr1_ne : r₁ ≠ 0) (hr2_ne : r₂ ≠ 0)
    (hord : ‖r₁‖ ^ 2 ≤ ‖r₂‖ ^ 2)
    (hred : 2 * |inner ℝ r₁ r₂| ≤ ‖r₁‖ ^ 2)
    (harea : ‖r₁‖ ^ 2 * ‖r₂‖ ^ 2 - (inner ℝ r₁ r₂) ^ 2 = 3) :
    IsRootPairD4 r₁ r₂ := by
  have hmin1 : 2 ≤ ‖r₁‖ ^ 2 := Dj_min_norm_sq 4 r₁ hr1 hr1_ne
  have hmin2 : 2 ≤ ‖r₂‖ ^ 2 := Dj_min_norm_sq 4 r₂ hr2 hr2_ne
  have hinner_sq : (inner ℝ r₁ r₂) ^ 2 ≤ (‖r₁‖ ^ 2) ^ 2 / 4 := by
    have h1 : (2 * |inner ℝ r₁ r₂|) ^ 2 ≤ (‖r₁‖ ^ 2) ^ 2 := by nlinarith [abs_nonneg (inner ℝ r₁ r₂)]
    rw [mul_pow, sq_abs] at h1
    linarith
  -- (3/4) (‖r₁‖²)² ≤ ‖r₁‖² ‖r₂‖² - ⟪r₁, r₂⟫² = 3 ⇒ ‖r₁‖² ≤ 2!
  have h34 : (3 / 4 : ℝ) * (‖r₁‖ ^ 2) ^ 2 ≤ 3 := by nlinarith
  have hr1_eq : ‖r₁‖ ^ 2 = 2 := by nlinarith
  -- Now 2 ‖r₂‖² - ⟪r₁, r₂⟫² = 3 and |⟪r₁, r₂⟫| ≤ 1, so 2 ‖r₂‖² ≤ 4 ⇒ ‖r₂‖² = 2!
  have hr2_eq : ‖r₂‖ ^ 2 = 2 := by nlinarith
  have hinner_eq : (inner ℝ r₁ r₂) ^ 2 = 1 := by nlinarith
  have habs : |inner ℝ r₁ r₂| = 1 := by
    have : |inner ℝ r₁ r₂| ^ 2 = 1 := by rw [sq_abs]; exact hinner_eq
    nlinarith [abs_nonneg (inner ℝ r₁ r₂)]
  exact ⟨hr1, hr2, hr1_eq, hr2_eq, habs⟩

/-! ## Section II.3: Sharp angular-resolution threshold `‖A‖ ≤ 1/2` -/

/-- Part 7, §II.3: Limiting coefficient identity `α / 3 = MProj` (`(√3 / 2) / 3 = 1 / (2 √3)`). -/
theorem part7_limiting_coeff_eq_MProj : (Real.sqrt 3 / 2) / 3 = MProj := by
  unfold MProj
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  linarith

/-- Part 7, §II.3 (Sharp angular threshold): For any continuous linear operator `A : E2 →L[ℝ] E2`,
we have `‖A (u - v)‖ ≤ 1` for ALL `u, v` in the closed unit disk (`‖u‖ ≤ 1, ‖v‖ ≤ 1`)
IF AND ONLY IF `‖A‖ ≤ 1 / 2`. -/
theorem part7_angular_threshold_half (A : E2 →L[ℝ] E2) :
    (∀ u v : E2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖A (u - v)‖ ≤ 1) ↔ ‖A‖ ≤ 1 / 2 := by
  constructor
  · intro h
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E2 := (1 / ‖x‖) • x
      have hu : ‖u‖ ≤ 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hnx.ne']
      have hnu : ‖-u‖ ≤ 1 := by rw [norm_neg]; exact hu
      have h2 := h u (-u) hu hnu
      have hdiff : u - (-u) = (2 / ‖x‖) • x := by
        dsimp [u]; rw [sub_neg_eq_add, ← add_smul]; congr 1; ring
      rw [hdiff, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
      have hmul : 2 * ‖A x‖ ≤ ‖x‖ := by
        have := mul_le_mul_of_nonneg_left h2 hnx.le
        have hlhs : ‖x‖ * (2 / ‖x‖ * ‖A x‖) = 2 * ‖A x‖ := by field_simp [hnx.ne']
        linarith
      linarith
  · intro hA u v hu hv
    have hdiff : ‖u - v‖ ≤ 2 := by
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
        _ ≤ 1 + 1 := add_le_add hu hv
        _ = 2 := by norm_num
    calc ‖A (u - v)‖ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm (u - v)
      _ ≤ (1 / 2) * 2 := mul_le_mul hA hdiff (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num

/-! ## Section III.3: Tube-covering formulation -/

/-- Part 7, §III.3 (Cauchy-Schwarz tube-covering lower bound):
If `N` covered occurrences are assigned to `K > 0` tubes with counts `c : Fin K → ℕ`
(`∑ c i = N`) such that every pair within the same tube is counted in the close-pair count
`P ≥ ∑ (c i)²`, and `N ≥ (1/2 - τ) |D_R| |D_L|` while `K ≤ (√3/2 + τ) |D_R|` (`0 ≤ τ < 1/2`),
then `P / (|D_R| |D_L|²) ≥ (1/2 - τ)² / (√3/2 + τ)`. -/
theorem part7_tube_covering_cauchy_schwarz {K : ℕ} (hK_pos : 0 < K)
    (c : Fin K → ℕ) {P dR dL τ : ℝ}
    (hdR : 0 < dR) (hdL : 0 < dL) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1 / 2)
    (hP : ∑ i : Fin K, ((c i : ℝ)) ^ 2 ≤ P)
    (hN : (1 / 2 - τ) * dR * dL ≤ ∑ i : Fin K, (c i : ℝ))
    (hK_le : (K : ℝ) ≤ (Real.sqrt 3 / 2 + τ) * dR) :
    (1 / 2 - τ) ^ 2 / (Real.sqrt 3 / 2 + τ) ≤ P / (dR * dL ^ 2) := by
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hα_pos : 0 < Real.sqrt 3 / 2 + τ := by positivity
  -- Cauchy-Schwarz: (∑ c_i)² ≤ K * ∑ c_i² ≤ K * P!
  have hcs : (∑ i : Fin K, (c i : ℝ)) ^ 2 ≤ (K : ℝ) * ∑ i : Fin K, (c i : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ => (1 : ℝ)) (fun i => (c i : ℝ))
    simpa using h
  have hKP : ((1 / 2 - τ) * dR * dL) ^ 2 ≤ (K : ℝ) * P := by
    have hN_nn : 0 ≤ (1 / 2 - τ) * dR * dL := mul_nonneg (mul_nonneg (by linarith) hdR.le) hdL.le
    have h1 : ((1 / 2 - τ) * dR * dL) ^ 2 ≤ (∑ i : Fin K, (c i : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hN_nn hN 2
    have h2 : (K : ℝ) * ∑ i : Fin K, (c i : ℝ) ^ 2 ≤ (K : ℝ) * P :=
      mul_le_mul_of_nonneg_left hP hK_r.le
    linarith
  have hP_nn : 0 ≤ P := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) hP
  have hKP2 : ((1 / 2 - τ) * dR * dL) ^ 2 ≤ ((Real.sqrt 3 / 2 + τ) * dR) * P := by
    exact hKP.trans (mul_le_mul_of_nonneg_right hK_le hP_nn)
  rw [div_le_div_iff₀ hα_pos (by positivity)]
  -- Need (1/2 - τ)² * (dR * dL²) ≤ P * (√3/2 + τ), which follows by dividing hKP2 by dR > 0!
  have hmul : dR * ((1 / 2 - τ) ^ 2 * (dR * dL ^ 2)) ≤ dR * (P * (Real.sqrt 3 / 2 + τ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hdR

/-- Part 7, §III.3: For every `η > 0`, there exists `τ > 0` (`τ < 1/2`) such that
`(1/2 - τ)² / (√3/2 + τ) > MProj - η`. -/
theorem part7_tube_covering_exceeds_threshold {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ MProj - η < (1 / 2 - τ) ^ 2 / (Real.sqrt 3 / 2 + τ) := by
  -- Note MProj - (1/2 - τ)² / (α + τ) = ((1/4) τ + α (τ - τ²)) / (α (α + τ)) ≤ (5/4) τ / α² ≤ 2 τ!
  -- So choosing τ = min(1/4, η / 3) works!
  let τ : ℝ := min (1 / 4) (η / 3)
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_lt : τ < 1 / 2 := by
    have : τ ≤ 1 / 4 := min_le_left _ _
    linarith
  have hτ_le_η : τ ≤ η / 3 := min_le_right _ _
  refine ⟨τ, hτ_pos, hτ_lt, ?_⟩
  rw [← part7_MProj_eq_w_sq_div_alpha]
  set α : ℝ := Real.sqrt 3 / 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_sq : α ^ 2 = 3 / 4 := by
    dsimp [α]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden : 0 < α * (α + τ) := by positivity
  have hdiff : ((1 / 2 : ℝ) ^ 2) / α - (1 / 2 - τ) ^ 2 / (α + τ) =
      (τ * (1 / 4 + α - α * τ)) / (α * (α + τ)) := by
    field_simp [hα_pos.ne', (by linarith : α + τ ≠ 0)]; ring
  have hdiff_lt : (τ * (1 / 4 + α - α * τ)) / (α * (α + τ)) < η := by
    rw [div_lt_iff₀ hden]
    -- α > 0.86, so α² = 3/4 = 0.75, while 1/4 + α < 1.25 < 2.25 = 3 * (3/4)!
    have hα_lt : α < 1 := by
      dsimp [α]; have : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    have hnum_lt : τ * (1 / 4 + α - α * τ) < (5 / 4) * τ := by
      have h1 : 1 / 4 + α - α * τ < 5 / 4 := by nlinarith
      calc τ * (1 / 4 + α - α * τ) < τ * (5 / 4) := mul_lt_mul_of_pos_left h1 hτ_pos
        _ = (5 / 4) * τ := by ring
    have hrhs_ge : (3 * τ) * (3 / 4) ≤ η * (α * (α + τ)) := by
      have h1 : 3 * τ ≤ η := by linarith
      have h2 : (3 / 4 : ℝ) ≤ α * (α + τ) := by nlinarith [hα_sq]
      exact mul_le_mul h1 h2 (by norm_num) hη.le
    linarith
  linarith

end D4Rigidity
