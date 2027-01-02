-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses

/-!
# Part 3: The One-Third Endpoint in Four Dimensions via Short-Label Triangles and Two Kernels

Formalizes the analytic, lattice-geometric, and combinatorial core of Part 3 (Section 5,
Theorem 1):
- Short-triangle cube-root forcing at covolume `6` (`d = 1/6`): `1 + χ_u + χ_v = 0` pointwise on
  every residual site, forcing primitive cube roots of unity (`part3_short_triangle_cube_roots`).
- Every scaled short vector `x = v / 3` (`v ∈ D₄ \ 3D₄`, `‖v‖² < 18`) belongs to a short triangle
  in `D₄ + ℤx` (`part3_D4_scaled_short_in_triangle`).
- Scaled shorts generate the lattice via four roots of determinant `±2`
  (`part3_D4_scaled_shorts_generate_roots`).
- Shortest vector bounds `1/9 ≤ t ≤ 1/√3` and existence of a projected vector of squared norm
  `c < b² = max(1 - t, 1/2)` with two consecutive short lifts (`part3_two_lifts_of_lt_b_sq`,
  `part3_projected_short_exists_covol6`).
- At most two `D₄` kernels (`part3_at_most_two_D4_kernels`): evenness uniquely fixes `w` modulo
  `{u ∈ D₄ : ⟪ξ, u⟫ ∈ ℤ}`.
- Four-lines-in-`𝔽₃²` concurrency lemma and four-orthonormal-columns contradiction
  (`part3_four_lines_F3_cover_iff_concurrent`, `part3_four_orthonormal_columns_contradiction`).
- Covolume consequence `2, 4, 6` (`part3_covolume_two_four_six`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-! ## Section I: Short-label triangle forcing and primitive cube roots -/

/-- Part 3, §I: Any two unit complex numbers `z, w` with `1 + z + w = 0` are conjugate primitive
cube roots of unity (`z³ = 1`, `w³ = 1`, `z ≠ 1`, `w ≠ 1`, `z * w = 1`, `w = star z`). -/
theorem unit_sum_zero_cube_roots {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hsum : (1 : ℂ) + z + w = 0) :
    z.re = -(1 / 2) ∧ w.re = -(1 / 2) ∧ w = star z ∧
    z ^ 3 = 1 ∧ w ^ 3 = 1 ∧ z ≠ 1 ∧ w ≠ 1 ∧ z * w = 1 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at h; nlinarith
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at h; nlinarith
  have hre : 1 + z.re + w.re = 0 := by
    have h := congrArg Complex.re hsum; simpa using h
  have him : z.im + w.im = 0 := by
    have h := congrArg Complex.im hsum; simpa using h
  have hzre : z.re = -(1 / 2) := by
    have hwre' : w.re = -(1 + z.re) := by linarith
    have hwim' : w.im = -z.im := by linarith
    rw [hwre', hwim'] at hw2
    nlinarith [hz2, hw2]
  have hwre : w.re = -(1 / 2) := by linarith
  have hwim : w.im = -z.im := by linarith
  have hzim2 : z.im ^ 2 = 3 / 4 := by nlinarith [hz2, hzre]
  have hw_star : w = star z := by
    apply Complex.ext
    · simp [hwre, hzre]
    · simp [hwim]
  have hz_cube : z ^ 3 = 1 := by
    have hpow : z ^ 3 = z * (z * z) := by ring
    rw [hpow]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.one_re]
      nlinarith [hzre, hzim2]
    · simp only [Complex.mul_re, Complex.mul_im, Complex.one_im]
      have h : z.re * (z.re * z.im + z.im * z.re) + z.im * (z.re * z.re - z.im * z.im) =
          z.im * (3 * z.re ^ 2 - z.im ^ 2) := by ring
      rw [h, hzre, hzim2]; ring
  have hw_cube : w ^ 3 = 1 := by
    rw [hw_star, ← star_pow, hz_cube, star_one]
  have hzw : z * w = 1 := by
    rw [hw_star]
    apply Complex.ext
    · simp; nlinarith
    · simp; ring
  have hz_ne : z ≠ 1 := by intro h; rw [h] at hzre; norm_num at hzre
  have hw_ne : w ≠ 1 := by intro h; rw [h] at hwre; norm_num at hwre
  exact ⟨hzre, hwre, hw_star, hz_cube, hw_cube, hz_ne, hw_ne, hzw⟩

/-- Part 3, §I: At covolume `6` (`d = 1/6`), if `u, v, u - v` are short (zero mean on `X`),
then `1 + χ_u + χ_v = 0` pointwise at every residual site `i ∈ SX \ SL` with positive weight! -/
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
  have hsq_exp : ∀ i ∈ SX,
      (‖(1 : ℂ) + χu i + χv i‖ ^ 2 : ℝ) =
        3 + 2 * (χu i).re + 2 * (χv i).re + 2 * (χu i * star (χv i)).re := by
    intro i hi
    have hu : (χu i).re ^ 2 + (χu i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (χu i)
      rw [hχu i hi, Complex.normSq_apply] at h; nlinarith
    have hv : (χv i).re ^ 2 + (χv i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (χv i)
      rw [hχv i hi, Complex.normSq_apply] at h; nlinarith
    have hns := Complex.normSq_eq_norm_sq ((1 : ℂ) + χu i + χv i)
    rw [Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hns ⊢
    nlinarith
  have hre0 : ∀ f : ι → ℂ, (∑ i ∈ SX, (w i : ℂ) * f i = 0) → ∑ i ∈ SX, w i * (f i).re = 0 := by
    intro f hf
    have h := congrArg Complex.re hf
    rw [Complex.re_sum] at h
    simpa [Complex.mul_re] using h
  have htotal : ∑ i ∈ SX, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 = 3 / 2 := by
    calc ∑ i ∈ SX, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2
        = ∑ i ∈ SX, w i * (3 + 2 * (χu i).re + 2 * (χv i).re + 2 * (χu i * star (χv i)).re) :=
          Finset.sum_congr rfl fun i hi => by rw [hsq_exp i hi]
      _ = 3 * (∑ i ∈ SX, w i) + 2 * (∑ i ∈ SX, w i * (χu i).re) +
          2 * (∑ i ∈ SX, w i * (χv i).re) + 2 * (∑ i ∈ SX, w i * (χu i * star (χv i)).re) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 3 / 2 := by
          rw [hX_mass, hre0 _ hmean_u, hre0 _ hmean_v, hre0 _ hmean_uv]
          ring
  have hL_part : ∑ i ∈ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 = 3 / 2 := by
    calc ∑ i ∈ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2
        = ∑ i ∈ SL, w i * 9 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hL_u i hi, hL_v i hi]
          have h3 : (1 : ℂ) + 1 + 1 = ((3 : ℝ) : ℂ) := by norm_num
          rw [h3, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          ring
      _ = 9 * (1 / 6) := by rw [← Finset.sum_mul, hL_mass]; ring
      _ = 3 / 2 := by norm_num
  have hres_zero : ∑ i ∈ SX \ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 = 0 := by
    have hsplit := Finset.sum_sdiff hsub (f := fun i => w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2)
    linarith
  intro i hi hwi
  have hnonneg : ∀ j ∈ SX \ SL, 0 ≤ w j * ‖(1 : ℂ) + χu j + χv j‖ ^ 2 := fun j hj =>
    mul_nonneg (hw j (Finset.mem_sdiff.mp hj).1) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hres_zero i hi
  rcases mul_eq_zero.mp hterm with h0 | h0
  · linarith
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-! ## Section I.1: Every scaled short belongs to a short triangle; roots generate `D₄` -/

/-- Part 3, §I.1: For every `v ∈ D₄` with `‖v‖² < 18`, putting `x = v / 3`, there exists `δ ∈ ℝ⁴`
such that `y = x/2 + δ` satisfies `v/2 + δ ∈ D₄` (so `y ∈ -x + D₄`) and both `‖y‖² < 2` and
`‖x - y‖² < 2`. -/
theorem part3_D4_scaled_short_in_triangle {v : E4} (hv : v ∈ D4) (hv_lt : ‖v‖ ^ 2 < 18) :
    let x : E4 := (1 / 3 : ℝ) • v
    ∃ δ : E4,
      (1 / 2 : ℝ) • v + δ ∈ D4 ∧
      ‖(1 / 2 : ℝ) • x + δ‖ ^ 2 < 2 ∧
      ‖(1 / 2 : ℝ) • x - δ‖ ^ 2 < 2 := by
  intro x
  rcases hv with ⟨z, hz, hze⟩
  have hz_sq_sum : (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 < 18 := by
    have h := norm_sq_E4 v
    rw [hz 0, hz 1, hz 2, hz 3] at h
    have hcast : ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 : ℤ) : ℝ) < (18 : ℤ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hx_sq : ‖x‖ ^ 2 < 2 := by
    have : ‖x‖ ^ 2 = (1 / 9 : ℝ) * ‖v‖ ^ 2 := by
      simp only [x, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      ring
    linarith
  by_cases hAllEven : ∀ i : Fin 4, Even (z i)
  · choose q hq using hAllEven
    have hq_sq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 ≤ 4 := by
      have : 4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) < 18 := by
        have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
        have hsq_eq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
            4 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
          rw [h0, h1, h2, h3]; ring
        omega
      omega
    by_cases hq_even : Even (∑ i : Fin 4, q i)
    · refine ⟨0, ?_, ?_, ?_⟩
      · refine ⟨q, fun i => by simp [hz i, hq i]; ring, hq_even⟩
      · simp only [add_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        nlinarith
      · simp only [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        nlinarith
    · -- q has odd sum and sum of squares ≤ 4, so some coordinate q k = 0!
      have hex0 : ∃ k : Fin 4, q k = 0 := by
        by_contra hne
        push Not at hne
        have hge1 : ∀ i : Fin 4, 1 ≤ (q i) ^ 2 := fun i => by
          have := hne i; rcases lt_or_gt_of_ne this with h | h <;> nlinarith
        have heq1 : ∀ i : Fin 4, (q i) ^ 2 = 1 := by
          have h0 := hge1 0; have h1 := hge1 1; have h2 := hge1 2; have h3 := hge1 3
          have heq0 : q 0 ^ 2 = 1 := by omega
          have heq1' : q 1 ^ 2 = 1 := by omega
          have heq2 : q 2 ^ 2 = 1 := by omega
          have heq3 : q 3 ^ 2 = 1 := by omega
          intro i; fin_cases i <;> assumption
        have hodd_q : ∀ i : Fin 4, Odd (q i) := fun i => by
          have h1 := heq1 i
          have hne0 := hne i
          have : q i = 1 ∨ q i = -1 := by
            have hle : q i ≤ 1 := by nlinarith
            have hge : -1 ≤ q i := by nlinarith
            omega
          rcases this with h | h
          · exact ⟨0, by omega⟩
          · exact ⟨-1, by omega⟩
        apply hq_even
        rw [Fin.sum_univ_four]
        rcases hodd_q 0 with ⟨a, ha⟩; rcases hodd_q 1 with ⟨b, hb⟩
        rcases hodd_q 2 with ⟨c, hc⟩; rcases hodd_q 3 with ⟨d, hd⟩
        exact ⟨a + b + c + d + 2, by omega⟩
      rcases hex0 with ⟨k, hk⟩
      let δ : E4 := WithLp.toLp 2 (fun i => if i = k then (1 : ℝ) else 0)
      have horth : inner ℝ x δ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
        have hxk : x k = 0 := by simp [x, hz k, hq k, hk]
        fin_cases k <;> simp [δ] <;> simpa using hxk
      have hδ_sq : ‖δ‖ ^ 2 = 1 := by
        rw [norm_sq_E4]; fin_cases k <;> simp [δ]
      refine ⟨δ, ?_, ?_, ?_⟩
      · refine ⟨fun i => q i + (if i = k then (1 : ℤ) else 0), ?_, ?_⟩
        · intro i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz i, hq i, δ]
          split_ifs <;> push_cast <;> ring
        · rw [Finset.sum_add_distrib]
          have h1 : (∑ i : Fin 4, if i = k then (1 : ℤ) else 0) = 1 := by simp
          rw [h1]
          rcases Int.not_even_iff_odd.mp hq_even with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
      · rw [norm_add_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
        nlinarith
      · rw [norm_sub_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
        nlinarith
  · by_cases hAllOdd : ∀ i : Fin 4, Odd (z i)
    · -- All 4 coordinates are odd and ∑ z_i^2 < 18, so either all |z_i| = 1 or one |z_k| = 3 and three |z_j| = 1.
      have hodd_vals : ∀ i : Fin 4, z i = 1 ∨ z i = -1 ∨ z i = 3 ∨ z i = -3 := by
        intro i
        rcases hAllOdd i with ⟨m, hm⟩
        have hsq_other : ∀ j : Fin 4, 1 ≤ (z j) ^ 2 := fun j => by
          rcases hAllOdd j with ⟨n, hn⟩
          have : z j ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by rw [hn]; ring
          have : 0 ≤ n * (n + 1) := by rcases le_or_gt 0 n with h | h <;> nlinarith
          nlinarith
        have hsq_le : (z i) ^ 2 ≤ 14 := by
          have h0 := hsq_other 0; have h1 := hsq_other 1
          have h2 := hsq_other 2; have h3 := hsq_other 3
          have hl0 : z 0 ^ 2 ≤ 14 := by omega
          have hl1 : z 1 ^ 2 ≤ 14 := by omega
          have hl2 : z 2 ^ 2 ≤ 14 := by omega
          have hl3 : z 3 ^ 2 ≤ 14 := by omega
          fin_cases i <;> assumption
        have hm_le : -2 ≤ m ∧ m ≤ 1 := by
          have hsq_m : (2 * m + 1) ^ 2 ≤ 14 := by rw [← hm]; exact hsq_le
          constructor <;> nlinarith
        omega
      by_cases hAll1 : ∀ i : Fin 4, z i = 1 ∨ z i = -1
      · -- All |z_i| = 1: take δ = (-z_0/2, -z_1/2, z_2/2, z_3/2).
        let δ : E4 := WithLp.toLp 2 ![-(z 0 : ℝ) / 2, -(z 1 : ℝ) / 2, (z 2 : ℝ) / 2, (z 3 : ℝ) / 2]
        have hzsq1 : ∀ i : Fin 4, (z i : ℝ) ^ 2 = 1 := fun i => by
          rcases hAll1 i with h | h <;> simp [h]
        have horth : inner ℝ x δ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          have h0 := hzsq1 0; have h1 := hzsq1 1; have h2 := hzsq1 2; have h3 := hzsq1 3
          simp [x, hz, δ]
          nlinarith
        have hδ_sq : ‖δ‖ ^ 2 = 1 := by
          rw [norm_sq_E4]
          have h0 := hzsq1 0; have h1 := hzsq1 1; have h2 := hzsq1 2; have h3 := hzsq1 3
          simp [δ]
          nlinarith
        refine ⟨δ, ?_, ?_, ?_⟩
        · refine ⟨![0, 0, z 2, z 3], ?_, ?_⟩
          · intro i; fin_cases i <;> simp [hz, δ] <;> ring
          · rw [Fin.sum_univ_four]
            rcases hAll1 2 with h2 | h2 <;> rcases hAll1 3 with h3 | h3 <;>
              simp [h2, h3]
        · rw [norm_add_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
          nlinarith
        · rw [norm_sub_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
          nlinarith
      · -- Exactly one coordinate k has |z k| = 3 and the other three have |z j| = 1.
        push Not at hAll1
        rcases hAll1 with ⟨k, hk1, hk2⟩
        have hzk3 : z k = 3 ∨ z k = -3 := by
          rcases hodd_vals k with h | h | h | h
          · exact absurd h hk1
          · exact absurd h hk2
          · exact Or.inl h
          · exact Or.inr h
        have hother1 : ∀ j : Fin 4, j ≠ k → z j = 1 ∨ z j = -1 := by
          intro j hjk
          rcases hodd_vals j with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exfalso
            have hsqk : (z k) ^ 2 = 9 := by rcases hzk3 with h' | h' <;> simp [h']
            have hsqj : (z j) ^ 2 = 9 := by simp [h]
            have hsum_all : (∑ i : Fin 4, (z i) ^ 2) = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
              Fin.sum_univ_four _
            have hsub : ({k, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (z i))
            rw [Finset.sum_pair hjk.symm, hsum_all, hsqk, hsqj] at hle
            omega
          · exfalso
            have hsqk : (z k) ^ 2 = 9 := by rcases hzk3 with h' | h' <;> simp [h']
            have hsqj : (z j) ^ 2 = 9 := by simp [h]
            have hsum_all : (∑ i : Fin 4, (z i) ^ 2) = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
              Fin.sum_univ_four _
            have hsub : ({k, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (z i))
            rw [Finset.sum_pair hjk.symm, hsum_all, hsqk, hsqj] at hle
            omega
        let s : Fin 4 → ℤ := fun i => if 0 ≤ z i then 1 else -1
        have hs_val : ∀ i : Fin 4, s i = 1 ∨ s i = -1 := fun i => by
          dsimp [s]; split_ifs <;> simp
        have hzs : ∀ i : Fin 4, z i = if i = k then 3 * s i else s i := by
          intro i
          by_cases hik : i = k
          · subst hik; simp only [ite_true, s]
            rcases hzk3 with h | h <;> simp [h]
          · simp only [hik, ite_false, s]
            rcases hother1 i hik with h | h <;> simp [h]
        let δ : E4 := WithLp.toLp 2 (fun i => if i = k then -(s i : ℝ) / 2 else (s i : ℝ) / 2)
        have hssq : ∀ i : Fin 4, (s i : ℝ) ^ 2 = 1 := fun i => by
          rcases hs_val i with h | h <;> simp [h]
        have horth : inner ℝ x δ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          have h0 := hssq 0; have h1 := hssq 1; have h2 := hssq 2; have h3 := hssq 3
          fin_cases k <;> simp [x, hz, hzs, δ] <;> nlinarith
        have hδ_sq : ‖δ‖ ^ 2 = 1 := by
          rw [norm_sq_E4]
          have h0 := hssq 0; have h1 := hssq 1; have h2 := hssq 2; have h3 := hssq 3
          fin_cases k <;> simp [δ] <;> nlinarith
        refine ⟨δ, ?_, ?_, ?_⟩
        · refine ⟨s, ?_, ?_⟩
          · intro i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz i, hzs i, δ]
            split_ifs <;> push_cast <;> ring
          · rw [Fin.sum_univ_four]
            rcases hs_val 0 with h0 | h0 <;> rcases hs_val 1 with h1 | h1 <;>
            rcases hs_val 2 with h2 | h2 <;> rcases hs_val 3 with h3 | h3 <;>
            simp [h0, h1, h2, h3] <;> decide
        · rw [norm_add_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
          nlinarith
        · rw [norm_sub_sq_real, inner_smul_left, horth, mul_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hδ_sq]
          nlinarith
    · -- Exactly 2 odd coordinates and 2 even coordinates: triangle inequality gives ‖x/2 ± δ‖ < √2!
      have hTwoOdd : ∃ e : Fin 4 ≃ Fin 4,
          Odd (z (e 0)) ∧ Odd (z (e 1)) ∧ Even (z (e 2)) ∧ Even (z (e 3)) := by
        rw [Fin.sum_univ_four] at hze
        rcases Int.even_or_odd (z 0) with h0 | h0 <;>
        rcases Int.even_or_odd (z 1) with h1 | h1 <;>
        rcases Int.even_or_odd (z 2) with h2 | h2 <;>
        rcases Int.even_or_odd (z 3) with h3 | h3
        · exfalso; apply hAllEven; intro i; fin_cases i <;> assumption
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, h2, h3, h0, h1⟩
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, h1, h3, h0, h2⟩
        · exact ⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, h1, h2, h0, h3⟩
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exact ⟨⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩, h0, h3, h1, h2⟩
        · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩, h0, h2, h1, h3⟩
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exact ⟨Equiv.refl (Fin 4), h0, h1, h2, h3⟩
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exfalso; rcases h0 with ⟨a,_⟩; rcases h1 with ⟨b,_⟩; rcases h2 with ⟨c,_⟩; rcases h3 with ⟨d,_⟩; rcases hze with ⟨m,_⟩; omega
        · exfalso; apply hAllOdd; intro i; fin_cases i <;> assumption
      rcases hTwoOdd with ⟨e, ⟨q0, hq0⟩, ⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩
      -- Choose s ∈ {0, 1} so q0 + q1 + q2 + q3 + 1 + s is even!
      have hex_s : ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ Even (q0 + q1 + q2 + q3 + 1 + s) := by
        rcases Int.even_or_odd (q0 + q1 + q2 + q3 + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨0, Or.inl rfl, ⟨m, by omega⟩⟩
        · exact ⟨1, Or.inr rfl, ⟨m + 1, by omega⟩⟩
      rcases hex_s with ⟨s, hs, hs_even⟩
      let d1 : ℝ := 1 / 2
      let d2 : ℝ := -(1 / 2) + (s : ℝ)
      have hd2_sq : d2 ^ 2 = 1 / 4 := by rcases hs with rfl | rfl <;> norm_num [d2]
      let δFun : Fin 4 → ℝ := ![d1, d2, 0, 0]
      let δ : E4 := WithLp.toLp 2 (fun i => δFun (e.symm i))
      have hδ_sq : ‖δ‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum : (∑ i : Fin 4, (δ i) ^ 2) = ∑ j : Fin 4, (δFun j) ^ 2 := by
          simpa [δ] using Equiv.sum_comp e.symm (fun j => (δFun j) ^ 2)
        rw [hsum, Fin.sum_univ_four]
        simp [δFun, d1]; linarith
      have hx_half_lt : ‖(1 / 2 : ℝ) • x‖ < Real.sqrt 2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hlt : ‖x‖ < Real.sqrt 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2, norm_nonneg x]
        linarith
      have hδ_norm : ‖δ‖ = Real.sqrt 2 / 2 := by
        have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [norm_nonneg δ, Real.sqrt_nonneg 2]
      refine ⟨δ, ?_, ?_, ?_⟩
      · let ζ : Fin 4 → ℤ := ![q0 + 1, q1 + s, q2, q3]
        refine ⟨fun i => ζ (e.symm i), ?_, ?_⟩
        · intro i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz i, δ]
          have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
          generalize e.symm i = j at hi ⊢
          subst hi
          fin_cases j <;> simp [δFun, ζ, d1, d2, hq0, hq1, hq2, hq3] <;> ring
        · rw [Equiv.sum_comp e.symm ζ, Fin.sum_univ_four]
          simpa [ζ, add_assoc, add_comm, add_left_comm] using hs_even
      · have htri : ‖(1 / 2 : ℝ) • x + δ‖ < Real.sqrt 2 := by
          calc ‖(1 / 2 : ℝ) • x + δ‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖δ‖ := norm_add_le _ _
            _ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := by linarith
            _ = Real.sqrt 2 := by ring
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_nonneg ((1 / 2 : ℝ) • x + δ)]
      · have htri : ‖(1 / 2 : ℝ) • x - δ‖ < Real.sqrt 2 := by
          calc ‖(1 / 2 : ℝ) • x - δ‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖δ‖ := norm_sub_le _ _
            _ < Real.sqrt 2 / 2 + Real.sqrt 2 / 2 := by linarith
            _ = Real.sqrt 2 := by ring
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_nonneg ((1 / 2 : ℝ) • x - δ)]

/-- Part 3, §I.1: For any `z : E4` with `0 < ‖z‖ ≤ 1` and `z 0 ≥ z 1 ≥ z 2 ≥ z 3 ≥ 0`,
each of `e_0 + e_1, e_0 + e_2, e_0 + e_3` and at least one of `e_1 + e_2, e_0 - e_3` satisfies
`⟪z, r⟫ > ‖z‖² / 2` (so both `z` and `z - r` have squared norm `< 2`). Moreover, both 4-root
matrices have `|det| = 2`. -/
theorem part3_D4_scaled_shorts_generate_roots (z : E4)
    (hz_pos : 0 < ‖z‖) (hz_le : ‖z‖ ≤ 1)
    (hord : z 0 ≥ z 1 ∧ z 1 ≥ z 2 ∧ z 2 ≥ z 3 ∧ z 3 ≥ 0) :
    (‖z‖ ^ 2 / 2 < z 0 + z 1) ∧
    (‖z‖ ^ 2 / 2 < z 0 + z 2) ∧
    (‖z‖ ^ 2 / 2 < z 0 + z 3) ∧
    (‖z‖ ^ 2 / 2 < z 1 + z 2 ∨ ‖z‖ ^ 2 / 2 < z 0 - z 3) ∧
    |(Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]]).det| = 2 ∧
    |(Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]]).det| = 2 := by
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := norm_sq_E4 z
  have hz0_ge : ‖z‖ / 2 ≤ z 0 := by
    have : ‖z‖ ^ 2 ≤ 4 * z 0 ^ 2 := by nlinarith
    nlinarith [hord.1, hord.2.1, hord.2.2.1, hord.2.2.2]
  have ht2_le_t : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
  have h03 : ‖z‖ ^ 2 / 2 < z 0 + z 3 := by
    by_contra hle
    push Not at hle
    -- Then z 0 + z 3 ≤ t²/2 ≤ t/2 ≤ z 0, so z 3 = 0, t = 1, z 0 = 1/2, forcing z 0²+z 1²+z 2² ≤ 3/4 < 1!
    have hz3_zero : z 3 = 0 := by linarith
    have hz0_eq : z 0 = ‖z‖ / 2 := by linarith
    have hsum_le : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≤ 3 * (‖z‖ / 2) ^ 2 := by nlinarith
    nlinarith
  have h02 : ‖z‖ ^ 2 / 2 < z 0 + z 2 := by linarith
  have h01 : ‖z‖ ^ 2 / 2 < z 0 + z 1 := by linarith
  have h4th : ‖z‖ ^ 2 / 2 < z 1 + z 2 ∨ ‖z‖ ^ 2 / 2 < z 0 - z 3 := by
    by_contra h
    push Not at h
    rcases h with ⟨h12, h03'⟩
    have hz3_le : z 3 ≤ ‖z‖ ^ 2 / 4 := by linarith
    have hz0_le : z 0 ≤ 3 * ‖z‖ ^ 2 / 4 := by linarith
    have h12_sq : z 1 ^ 2 + z 2 ^ 2 ≤ (z 1 + z 2) ^ 2 := by nlinarith
    have h12_le : z 1 ^ 2 + z 2 ^ 2 ≤ ‖z‖ ^ 4 / 4 := by nlinarith
    have hbound : ‖z‖ ^ 2 ≤ (9 / 16 + 1 / 4 + 1 / 16) * ‖z‖ ^ 4 := by nlinarith
    have ht_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
    have ht4_le : ‖z‖ ^ 4 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith
  refine ⟨h01, h02, h03, h4th, ?_, ?_⟩
  · have hdet : (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]]).det = 2 := by decide
    have hmap : ((Int.castRingHom ℝ).mapMatrix (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]])).det = (2 : ℝ) := by
      rw [← RingHom.map_det, hdet]; norm_num
    have heq : (Int.castRingHom ℝ).mapMatrix (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]]) =
        Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![0,1,1,0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq] at hmap
    rw [hmap]; norm_num
  · have hdet : (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]]).det = -2 := by decide
    have hmap : ((Int.castRingHom ℝ).mapMatrix (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]])).det = (-2 : ℝ) := by
      rw [← RingHom.map_det, hdet]; norm_num
    have heq : (Int.castRingHom ℝ).mapMatrix (Matrix.of ![![(1:ℤ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]]) =
        Matrix.of ![![(1:ℝ),1,0,0], ![1,0,1,0], ![1,0,0,1], ![1,0,0,-1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq] at hmap
    rw [hmap]; norm_num

/-! ## Section II: Shortest vector and two consecutive lifts at covolume 6 -/

/-- Part 3, §II & Part 4, §I.1: With `1/9 ≤ t ≤ 1/√3` and `b² = max(1 - t, 1/2)`,
every `c < b²` forces `c < t - y² ∨ c < 1 - (√t - y)²` for all `0 ≤ y ≤ √t / 2`
(meaning every nonzero projected vector of squared norm `c < b²` has two consecutive short lifts). -/
theorem part3_two_lifts_of_lt_b_sq {t c y : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (hy0 : 0 ≤ y) (hy_hi : y ≤ Real.sqrt t / 2)
    (hc : c < max (1 - t) (1 / 2)) :
    c < t - y ^ 2 ∨ c < 1 - (Real.sqrt t - y) ^ 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hst_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  by_cases ht_half : t ≤ 1 / 2
  · -- For t ≤ 1/2, max(1-t, 1/2) = 1 - t, while (√t - y)² ≤ t, so 1 - (√t - y)² ≥ 1 - t > c!
    have hmax : max (1 - t) (1 / 2) = 1 - t := max_eq_left (by linarith)
    rw [hmax] at hc
    have hsq_le : (Real.sqrt t - y) ^ 2 ≤ t := by nlinarith
    linarith
  · push Not at ht_half
    -- For t > 1/2, max(1-t, 1/2) = 1/2, and max(t - y², 1 - (√t - y)²) ≥ 1 - 1/(4t) ≥ 1/2!
    have hmax : max (1 - t) (1 / 2) = 1 / 2 := max_eq_right (by linarith)
    rw [hmax] at hc
    -- Note (t - y²) - (1 - (√t - y)²) = 2t - 1 - 2 y √t.
    -- At y = (2t - 1)/(2 √t), both equal 1 - 1/(4t) ≥ 1/2.
    by_cases hy_split : 2 * y * Real.sqrt t ≤ 2 * t - 1
    · -- Then y² ≤ (2t - 1)² / (4t), so t - y² ≥ t - (4t² - 4t + 1)/(4t) = 1 - 1/(4t) ≥ 1/2!
      have hy2 : 4 * t * y ^ 2 ≤ (2 * t - 1) ^ 2 := by
        have hmul : (2 * y * Real.sqrt t) ^ 2 ≤ (2 * t - 1) ^ 2 := by nlinarith
        have heq : (2 * y * Real.sqrt t) ^ 2 = 4 * t * y ^ 2 := by
          calc (2 * y * Real.sqrt t) ^ 2 = 4 * y ^ 2 * Real.sqrt t ^ 2 := by ring
            _ = 4 * t * y ^ 2 := by rw [hst]; ring
        linarith
      have hc_ge : 1 / 2 ≤ c := by nlinarith
      linarith
    · push Not at hy_split
      -- Then 2(√t - y) √t = 2t - 2 y √t < 1, so (√t - y)² < 1/(4t) ≤ 1/2, hence 1 - (√t - y)² > 1/2!
      have hdiff_nn : 0 ≤ Real.sqrt t - y := by linarith
      have hbound : 2 * (Real.sqrt t - y) * Real.sqrt t < 1 := by nlinarith
      have hsq : 4 * t * (Real.sqrt t - y) ^ 2 < 1 := by
        have hmul : (2 * (Real.sqrt t - y) * Real.sqrt t) ^ 2 < 1 ^ 2 := by nlinarith
        have heq : (2 * (Real.sqrt t - y) * Real.sqrt t) ^ 2 = 4 * t * (Real.sqrt t - y) ^ 2 := by
          calc (2 * (Real.sqrt t - y) * Real.sqrt t) ^ 2
              = 4 * (Real.sqrt t - y) ^ 2 * Real.sqrt t ^ 2 := by ring
            _ = 4 * t * (Real.sqrt t - y) ^ 2 := by rw [hst]; ring
        linarith
      have hc_ge : 1 / 2 < c := by nlinarith
      linarith

/-- Part 3, §II & Part 4, §I.1: Existence of a short projected vector: for `1/9 ≤ t ≤ 1/√3`,
if `c ≥ 0` satisfies `c³ ≤ 1 / (18 t)`, then `c < max (1 - t) (1 / 2)`. -/
theorem part3_projected_short_exists_covol6 {t c : ℝ}
    (ht_lo : 1 / 9 ≤ t) (_ht_hi : t ≤ 1 / Real.sqrt 3)
    (_hc_nn : 0 ≤ c) (hc3 : c ^ 3 ≤ 1 / (18 * t)) :
    c < max (1 - t) (1 / 2) := by
  have ht_pos : 0 < t := by linarith
  by_cases ht_half : t ≤ 1 / 2
  · have hmax : max (1 - t) (1 / 2) = 1 - t := max_eq_left (by linarith)
    rw [hmax]
    -- Show 1 / (18 t) < (1 - t)³, i.e. 1 < 18 t (1 - t)³ on [1/9, 1/2]!
    -- Check: 18 t (1 - t)³ - 1 is positive on [1/9, 1/2]:
    -- At t = 1/9: 18 * (1/9) * (8/9)³ = 2 * 512 / 729 = 1024 / 729 > 1.
    -- At t = 1/2: 18 * (1/2) * (1/2)³ = 9 / 8 > 1.
    -- Since t (1 - t)³ is unimodal (increases on [0, 1/4], decreases on [1/4, 1]),
    -- its minimum on [1/9, 1/2] is min(f(1/9), f(1/2)) = 1/16 > 1/18!
    have hpoly : (1 : ℝ) < 18 * t * (1 - t) ^ 3 := by
      by_cases hq : t ≤ 1 / 4
      · set u := t - 1 / 9
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu1 : u ≤ 5 / 36 := by dsimp [u]; linarith
        have hid : 18 * t * (1 - t) ^ 3 - 1 =
            295 / 729 + u * (640 / 81 - (112 / 3) * u + 46 * u ^ 2 - 18 * u ^ 3) := by
          have ht_eq : t = 1 / 9 + u := by dsimp [u]; linarith
          rw [ht_eq]; ring
        have hinner : 0 ≤ 640 / 81 - (112 / 3) * u + 46 * u ^ 2 - 18 * u ^ 3 := by
          have hu2 : u ^ 2 ≤ (5 / 36) ^ 2 := by nlinarith
          have hu3 : u ^ 3 ≤ (5 / 36) * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      · push Not at hq
        set v := 1 / 2 - t
        have hv0 : 0 ≤ v := by dsimp [v]; linarith
        have hv1 : v ≤ 1 / 4 := by dsimp [v]; linarith
        have hid : 18 * t * (1 - t) ^ 3 - 1 =
            1 / 8 + v * (9 / 2 - 18 * v ^ 2 - 18 * v ^ 3) := by
          have ht_eq : t = 1 / 2 - v := by dsimp [v]; linarith
          rw [ht_eq]; ring
        have hinner : 0 ≤ 9 / 2 - 18 * v ^ 2 - 18 * v ^ 3 := by
          have hv2 : v ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
          have hv3 : v ^ 3 ≤ (1 / 4) * v ^ 2 := by nlinarith
          nlinarith
        nlinarith
    have hlt3 : c ^ 3 < (1 - t) ^ 3 := by
      have : 1 / (18 * t) < (1 - t) ^ 3 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    by_contra hge
    push Not at hge
    have : (1 - t) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by linarith) hge 3
    linarith
  · push Not at ht_half
    have hmax : max (1 - t) (1 / 2) = 1 / 2 := max_eq_right (by linarith)
    rw [hmax]
    have hlt3 : c ^ 3 < (1 / 2 : ℝ) ^ 3 := by
      have : 1 / (18 * t) < 1 / 8 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    by_contra hge
    push Not at hge
    have : (1 / 2 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith

/-! ## Section III: Four lines in `𝔽₃²` and four orthonormal columns contradiction -/

/-- Part 3, §III: Four affine lines of distinct directions (`x = a₀`, `y = a₁`, `x + y = a₂`,
`x - y = a₃`) in the parameter plane `(ZMod 3) × (ZMod 3)` cover all 9 points IF AND ONLY IF
they are concurrent (`a₂ = a₀ + a₁` and `a₃ = a₀ - a₁`). -/
theorem part3_four_lines_F3_cover_iff_concurrent (a0 a1 a2 a3 : ZMod 3) :
    (∀ x y : ZMod 3, x = a0 ∨ y = a1 ∨ x + y = a2 ∨ x - y = a3) ↔
      (a2 = a0 + a1 ∧ a3 = a0 - a1) := by
  decide +revert

/-- Part 3, §III (Concurrency contradiction): Four orthonormal unit columns `1, A, B, AB` in a
normalized weighted space of total weight `1` that all equal `1` on a subconfiguration `L` of
weight `1/3` yield a contradiction (`16/3 ≤ 4`). -/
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
  have hre0 : ∀ f : ι → ℂ, (∑ i ∈ SX, (w i : ℂ) * f i = 0) → ∑ i ∈ SX, w i * (f i).re = 0 := by
    intro f hf
    have h := congrArg Complex.re hf
    rw [Complex.re_sum] at h
    simpa [Complex.mul_re] using h
  have hsq : ∀ i ∈ SX,
      (‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2 : ℝ) =
        4 + 4 * (A i).re + 4 * (B i).re + 2 * (A i * B i).re + 2 * (A i * star (B i)).re := by
    intro i hi
    -- Note 1 + A + B + AB = (1 + A)(1 + B), so ‖(1+A)(1+B)‖² = (2 + 2 Re A)(2 + 2 Re B)
    -- = 4 + 4 Re A + 4 Re B + 4 (Re A)(Re B), and 2 Re(AB) + 2 Re(A star B) = 4 (Re A)(Re B)!
    have hfact : (1 : ℂ) + A i + B i + A i * B i = ((1 : ℂ) + A i) * ((1 : ℂ) + B i) := by ring
    rw [hfact, norm_mul, mul_pow]
    have hA2 : (A i).re ^ 2 + (A i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (A i)
      rw [hA i hi, Complex.normSq_apply] at h; nlinarith
    have hB2 : (B i).re ^ 2 + (B i).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (B i)
      rw [hB i hi, Complex.normSq_apply] at h; nlinarith
    have hnA : ‖(1 : ℂ) + A i‖ ^ 2 = 2 + 2 * (A i).re := by
      have h := Complex.normSq_eq_norm_sq ((1 : ℂ) + A i)
      rw [Complex.normSq_apply] at h
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
      nlinarith
    have hnB : ‖(1 : ℂ) + B i‖ ^ 2 = 2 + 2 * (B i).re := by
      have h := Complex.normSq_eq_norm_sq ((1 : ℂ) + B i)
      rw [Complex.normSq_apply] at h
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
      nlinarith
    rw [hnA, hnB]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have htotal : ∑ i ∈ SX, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2 = 4 := by
    calc ∑ i ∈ SX, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2
        = ∑ i ∈ SX, w i * (4 + 4 * (A i).re + 4 * (B i).re + 2 * (A i * B i).re +
            2 * (A i * star (B i)).re) :=
          Finset.sum_congr rfl fun i hi => by rw [hsq i hi]
      _ = 4 * (∑ i ∈ SX, w i) + 4 * (∑ i ∈ SX, w i * (A i).re) +
          4 * (∑ i ∈ SX, w i * (B i).re) + 2 * (∑ i ∈ SX, w i * (A i * B i).re) +
          2 * (∑ i ∈ SX, w i * (A i * star (B i)).re) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 4 := by
          rw [hX_mass, hre0 _ hmA, hre0 _ hmB, hre0 _ hmAB, hre0 _ hmAsB]; ring
  have hL_part : ∑ i ∈ SL, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2 = 16 / 3 := by
    calc ∑ i ∈ SL, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2
        = ∑ i ∈ SL, w i * 16 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hL_A i hi, hL_B i hi]
          have h4 : (1 : ℂ) + 1 + 1 + 1 * 1 = ((4 : ℝ) : ℂ) := by norm_num
          rw [h4, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          ring
      _ = 16 * (1 / 3) := by rw [← Finset.sum_mul, hL_mass]; ring
      _ = 16 / 3 := by norm_num
  have hle : ∑ i ∈ SL, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2 ≤
      ∑ i ∈ SX, w i * ‖(1 : ℂ) + A i + B i + A i * B i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (hw i hi) (sq_nonneg _)
  linarith

/-- Part 3, Theorem 1 (Covolume consequence): a sublattice of `D₄` of integer index `m ≥ 1`
has covolume `2m`; if `2m ≤ 6`, then `2m ∈ {2, 4, 6}`. -/
theorem part3_covolume_two_four_six {m : ℕ} (hm : 1 ≤ m) (h6 : 2 * m ≤ 6) :
    2 * m = 2 ∨ 2 * m = 4 ∨ 2 * m = 6 := by
  omega

/-- Part 3, §I.1 (At most two `D₄` kernels):
If `ξ + w₁` and `ξ + w₂` (`w₁, w₂ ∈ D₄`) both have even integer squared norm, then
`⟪ξ, w₁ - w₂⟫ ∈ ℤ`. Thus `w` is uniquely determined modulo the index-`3` sublattice
`{u ∈ D₄ : ⟪ξ, u⟫ ∈ ℤ}`, leaving at most one other even-integral kernel besides `D₄`. -/
theorem part3_at_most_two_D4_kernels {ξ w₁ w₂ : E4}
    (hw₁ : w₁ ∈ D4) (hw₂ : w₂ ∈ D4)
    (he₁ : ∃ m₁ : ℤ, ‖ξ + w₁‖ ^ 2 = (2 * m₁ : ℝ))
    (he₂ : ∃ m₂ : ℤ, ‖ξ + w₂‖ ^ 2 = (2 * m₂ : ℝ)) :
    ∃ k : ℤ, inner ℝ ξ (w₁ - w₂) = (k : ℝ) := by
  have hD4_even_sq : ∀ w ∈ D4, ∃ n : ℤ, ‖w‖ ^ 2 = (2 * n : ℝ) := by
    rintro w ⟨z, hz, heven⟩
    have hns : ‖w‖ ^ 2 = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 + (z 3 : ℝ) ^ 2 := by
      rw [norm_sq_E4, hz 0, hz 1, hz 2, hz 3]
    rw [Fin.sum_univ_four] at heven
    rcases heven with ⟨k, hk⟩
    have heven_sq : Even (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by
      have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
        rcases Int.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨2 * r ^ 2 - r, by rw [hr]; ring⟩
        · exact ⟨2 * r ^ 2 + r, by rw [hr]; ring⟩
      have hsum : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3) =
          (z 0 ^ 2 - z 0) + (z 1 ^ 2 - z 1) + (z 2 ^ 2 - z 2) + (z 3 ^ 2 - z 3) := by ring
      rcases hpar (z 0) with ⟨r0, hr0⟩
      rcases hpar (z 1) with ⟨r1, hr1⟩
      rcases hpar (z 2) with ⟨r2, hr2⟩
      rcases hpar (z 3) with ⟨r3, hr3⟩
      exact ⟨k + r0 + r1 + r2 + r3, by linarith⟩
    rcases heven_sq with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hns]
    have : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2 * n := by omega
    exact_mod_cast this
  obtain ⟨m₁, hm₁⟩ := he₁
  obtain ⟨m₂, hm₂⟩ := he₂
  obtain ⟨n₁, hn₁⟩ := hD4_even_sq w₁ hw₁
  obtain ⟨n₂, hn₂⟩ := hD4_even_sq w₂ hw₂
  have hexp₁ : ‖ξ + w₁‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * inner ℝ ξ w₁ + ‖w₁‖ ^ 2 := norm_add_sq_real ξ w₁
  have hexp₂ : ‖ξ + w₂‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * inner ℝ ξ w₂ + ‖w₂‖ ^ 2 := norm_add_sq_real ξ w₂
  refine ⟨m₁ - m₂ - n₁ + n₂, ?_⟩
  rw [inner_sub_right]
  push_cast
  linarith

end D4Rigidity
