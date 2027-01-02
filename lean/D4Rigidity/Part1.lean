-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses

/-!
# Part 1: Half the Density on a Contained Lattice in Four Dimensions or One Dense Section

Formalizes the analytic and lattice-geometric core of Part 1 (Section 3, Theorems 1–2):
- Localization at covolume `≤ 4` forcing `d = 1/4` and pointwise phase `-1` on every residual site
  for every short vector (`part1_localization_sign`).
- Ball-volume obstructions in 4D (`π² / 32 > 1/4`) and 3D (`π √3 / 16 > 1/4`) excluding residual
  sites when no short reciprocal vectors exist (`part1_ball_volume_gt_quarter_4d`,
  `part1_ball_volume_gt_quarter_3d`).
- The explicit coset short-vector span lemma: every nonzero coset `v/2 + D₄` (`v ∈ D₄ \ 2D₄`)
  contains four linearly independent vectors of squared norm strictly below `2`
  (`part1_D4_coset_four_independent_shorts`).
- Covering radius bound `≤ 1` for `D₄` via nearest-integer rounding with parity correction
  (`part1_D4_covering_radius_le_one`) and strict `< 1` covering radius `1/√2` for `D₄/√2`
  (`part1_D4_div_sqrt2_covering_radius_lt_one`).
- Three-dimensional section short-pair existence and squared-area bound `< 1 < 25/16`
  (`part1_3d_short_pair_area`).
- Periodic section reduction for `2m` translates with an order-`m` subgroup coset
  (`part1_periodic_section_2m_covolume`).
- Exact self-duality of `D₄ / √2` via `Q₀`: `dualSet D4 = Q₀(D₄ / √2)`
  (`part1_D4_dual_eq_Q0_scaled`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex Pointwise

/-! ## Section I.1: Localization and ball-volume obstructions -/

/-- Part 1, §I.1 (Localization): if nonnegative weights `w` on a finite residual site set `S`
have total mass `ρ - d` with `ρ = 1/2` and `d ≥ 1/4`, and a unit-modulus phase `χ` has weighted
sum `-d` on `S`, then necessarily `d = 1/4` and `χ i = -1` at every site `i ∈ S` with `w i > 0`. -/
theorem part1_localization_sign {ι : Type*} (S : Finset ι) (w : ι → ℝ) (χ : ι → ℂ)
    (d : ℝ) (hd : 1 / 4 ≤ d)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hχ : ∀ i ∈ S, ‖χ i‖ = 1)
    (hmass : ∑ i ∈ S, w i = 1 / 2 - d)
    (hsum : ∑ i ∈ S, (w i : ℂ) * χ i = -(d : ℂ)) :
    d = 1 / 4 ∧ ∀ i ∈ S, 0 < w i → χ i = -1 := by
  have hre : ∑ i ∈ S, w i * (χ i).re = -d := by
    have h := congrArg Complex.re hsum
    rw [Complex.re_sum] at h
    simpa [Complex.mul_re] using h
  have hle_re : ∀ i ∈ S, -1 ≤ (χ i).re := by
    intro i hi
    have h1 : |(χ i).re| ≤ ‖χ i‖ := Complex.abs_re_le_norm (χ i)
    rw [hχ i hi] at h1
    exact (abs_le.mp h1).1
  have hsum_ge : -(1 / 2 - d) ≤ ∑ i ∈ S, w i * (χ i).re := by
    calc -(1 / 2 - d) = ∑ i ∈ S, w i * (-1) := by
          rw [← Finset.sum_mul, hmass]; ring
      _ ≤ ∑ i ∈ S, w i * (χ i).re := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hle_re i hi) (hw i hi)
  have hd_eq : d = 1 / 4 := by linarith
  refine ⟨hd_eq, ?_⟩
  have hdiff_zero : ∑ i ∈ S, w i * ((χ i).re + 1) = 0 := by
    have : ∑ i ∈ S, w i * ((χ i).re + 1) =
        (∑ i ∈ S, w i * (χ i).re) + ∑ i ∈ S, w i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hre, hmass, hd_eq]
    ring
  intro i hi hwi
  have hnonneg : ∀ j ∈ S, 0 ≤ w j * ((χ j).re + 1) := by
    intro j hj
    exact mul_nonneg (hw j hj) (by linarith [hle_re j hj])
  have hterm : w i * ((χ i).re + 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero i hi
  have hre_i : (χ i).re = -1 := by
    rcases mul_eq_zero.mp hterm with h0 | h0
    · linarith
    · linarith
  have hnorm_sq : (χ i).re ^ 2 + (χ i).im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq (χ i)
    rw [hχ i hi, Complex.normSq_apply] at hns
    nlinarith
  have him_i : (χ i).im = 0 := by nlinarith
  apply Complex.ext
  · simpa using hre_i
  · simpa using him_i

/-- Part 1, §I.1: The 4D ball of radius `1/2` has volume `π²/32 > 1/4`. -/
theorem part1_ball_volume_gt_quarter_4d : (1 / 4 : ℝ) < Real.pi ^ 2 / 32 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  nlinarith

/-- Part 1, §I.1: The 3D ball of radius `√3 / 4` has volume `π √3 / 16 > 1/4`. -/
theorem part1_ball_volume_gt_quarter_3d : (1 / 4 : ℝ) < Real.pi * Real.sqrt 3 / 16 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h3 : (1.73 : ℝ) < Real.sqrt 3 := by
    have hsq : (1.73 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  nlinarith

/-! ## Section I.2: Four independent shorts in every nonzero coset of `D₄` and covering radius -/

private lemma exists_sign_for_even_sum (a : ℤ) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ Even (a + s) := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨0, Or.inl rfl, ⟨k, by omega⟩⟩
  · exact ⟨1, Or.inr rfl, ⟨k + 1, by omega⟩⟩

/-- Helper: if `x : E4` has integer coordinates `z`, then `x ∈ D4 ↔ Even (∑ i, z i)`. -/
lemma mem_D4_of_int_coords {x : E4} (z : Fin 4 → ℤ) (hz : ∀ i, x i = (z i : ℝ))
    (he : Even (∑ i, z i)) : x ∈ D4 :=
  ⟨z, hz, he⟩

/-- Helper: `v ∈ (2 : ℝ) • D4` iff `v` has all even integer coordinates whose halves have even sum. -/
private lemma mem_two_smul_D4_iff {v : E4} :
    v ∈ (2 : ℝ) • D4 ↔ ∃ z : Fin 4 → ℤ, (∀ i, v i = 2 * (z i : ℝ)) ∧ Even (∑ i, z i) := by
  constructor
  · rintro ⟨w, ⟨z, hz, he⟩, rfl⟩
    exact ⟨z, fun i => by simp [hz i], he⟩
  · rintro ⟨z, hz, he⟩
    refine ⟨WithLp.toLp 2 (fun i => (z i : ℝ)), ⟨z, fun _ => rfl, he⟩, ?_⟩
    ext i
    simp [hz i]

/-- Part 1, §I.2: For every `v ∈ D₄ \ 2D₄`, the coset `v/2 + D₄` contains four linearly
independent vectors in `ℝ⁴`, each of squared Euclidean norm strictly less than `2`. -/
theorem part1_D4_coset_four_independent_shorts {v : E4} (hv : v ∈ D4)
    (hv2 : v ∉ (2 : ℝ) • D4) :
    ∃ u : Fin 4 → E4,
      (∀ i, u i - (1 / 2 : ℝ) • v ∈ D4) ∧
      (∀ i, ‖u i‖ ^ 2 < 2) ∧
      LinearIndependent ℝ u := by
  rcases hv with ⟨z, hz, hze⟩
  -- Count how many coordinates of z are odd; since ∑ z_i is even, the count is 0, 2, or 4.
  by_cases hAllEven : ∀ i : Fin 4, Even (z i)
  · -- Case 1: all 4 coordinates are even. Then z/2 has odd sum (since v ∉ 2 D₄).
    choose q hq using hAllEven
    have hq_odd : Odd (∑ i : Fin 4, q i) := by
      rcases Int.even_or_odd (∑ i : Fin 4, q i) with he | ho
      · exfalso
        apply hv2
        rw [mem_two_smul_D4_iff]
        exact ⟨q, fun i => by rw [hz i, hq i]; push_cast; ring, he⟩
      · exact ho
    let u : Fin 4 → E4 := fun k => WithLp.toLp 2 (fun i => if i = k then (1 : ℝ) else 0)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro k
      refine ⟨fun i => (if i = k then (1 : ℤ) else 0) - q i, ?_, ?_⟩
      · intro i
        simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hz i, hq i]
        split_ifs <;> push_cast <;> ring
      · rw [Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin 4, if i = k then (1 : ℤ) else 0) = 1 := by simp
        rw [h1]
        rcases hq_odd with ⟨m, hm⟩
        exact ⟨-m, by omega⟩
    · intro k
      rw [norm_sq_E4]
      fin_cases k <;> simp [u]
    · rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hk := congrArg (fun x : E4 => x k) hg
      simp only [PiLp.zero_apply, u] at hk
      rw [Fin.sum_univ_four] at hk
      fin_cases k <;> simp at hk ⊢ <;> linarith
  · by_cases hAllOdd : ∀ i : Fin 4, Odd (z i)
    · -- Case 2: all 4 coordinates are odd.
      choose q hq using hAllOdd
      obtain ⟨s, hs, hs_even⟩ := exists_sign_for_even_sum (∑ i : Fin 4, q i)
      let σ : ℝ := 1 - 2 * (s : ℝ)
      have hσ_sq : σ ^ 2 = 1 := by
        rcases hs with rfl | rfl <;> norm_num [σ]
      let u : Fin 4 → E4 := fun k =>
        match k.val with
        | 0 => WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, σ / 2]
        | 1 => WithLp.toLp 2 ![1 / 2, -(1 / 2), -(1 / 2), σ / 2]
        | 2 => WithLp.toLp 2 ![-(1 / 2), 1 / 2, -(1 / 2), σ / 2]
        | _ => WithLp.toLp 2 ![-(1 / 2), -(1 / 2), 1 / 2, σ / 2]
      refine ⟨u, ?_, ?_, ?_⟩
      · intro k
        have h0_mem : u 0 - (1 / 2 : ℝ) • v ∈ D4 := by
          refine ⟨![-q 0, -q 1, -q 2, -s - q 3], ?_, ?_⟩
          · intro i
            fin_cases i <;>
              simp [u, σ, hz, hq] <;> ring
          · rw [Fin.sum_univ_four]
            rcases hs_even with ⟨m, hm⟩
            rw [Fin.sum_univ_four] at hm
            exact ⟨-m, by simp; omega⟩
        have hdiff : u k - u 0 ∈ D4 := by
          fin_cases k
          · simp [zero_mem_Dj]
          · refine ⟨![0, -1, -1, 0], fun i => by fin_cases i <;> simp [u] <;> ring,
              ⟨-1, by decide⟩⟩
          · refine ⟨![-1, 0, -1, 0], fun i => by fin_cases i <;> simp [u] <;> ring,
              ⟨-1, by decide⟩⟩
          · refine ⟨![-1, -1, 0, 0], fun i => by fin_cases i <;> simp [u] <;> ring,
              ⟨-1, by decide⟩⟩
        have heq : u k - (1 / 2 : ℝ) • v = (u k - u 0) + (u 0 - (1 / 2 : ℝ) • v) := by abel
        rw [heq]
        exact add_mem_Dj hdiff h0_mem
      · intro k
        rw [norm_sq_E4]
        fin_cases k <;> simp [u] <;> nlinarith
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 := congrArg (fun x : E4 => x 0) hg
        have h1 := congrArg (fun x : E4 => x 1) hg
        have h2 := congrArg (fun x : E4 => x 2) hg
        have h3 := congrArg (fun x : E4 => x 3) hg
        simp [Fin.sum_univ_four, u] at h0 h1 h2 h3
        have hσ_ne : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num [σ]
        have hsum0 : g 0 + g 1 + g 2 + g 3 = 0 := by
          have : (g 0 + g 1 + g 2 + g 3) * (σ / 2) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exfalso; exact hσ_ne (by linarith)
        intro k
        fin_cases k <;> simp <;> linarith
    · -- Case 3: neither all even nor all odd; since ∑ z_i is even, exactly 2 coords are odd.
      -- Pick a permutation e : Fin 4 ≃ Fin 4 putting the two odd coords at 0, 1 and two even at 2, 3.
      have hTwoOdd : ∃ e : Fin 4 ≃ Fin 4,
          Odd (z (e 0)) ∧ Odd (z (e 1)) ∧ Even (z (e 2)) ∧ Even (z (e 3)) := by
        -- Decide by case split on the parities of z 0, z 1, z 2, z 3.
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
      obtain ⟨s, hs, hs_even⟩ := exists_sign_for_even_sum (q0 + q1 + q2 + q3)
      let b : ℝ := 1 / 2 - (s : ℝ)
      have hb_sq : b ^ 2 = 1 / 4 := by rcases hs with rfl | rfl <;> norm_num [b]
      have hb_ne : b ≠ 0 := by rcases hs with rfl | rfl <;> norm_num [b]
      -- Define coordinates in the permuted frame:
      let wFun : Fin 4 → Fin 4 → ℝ := fun k =>
        match k.val with
        | 0 => ![1 / 2, b, 0, 0]
        | 1 => ![-(1 / 2), b, 1, 0]
        | 2 => ![-(1 / 2), b, -1, 0]
        | _ => ![-(1 / 2), b, 0, 1]
      let u : Fin 4 → E4 := fun k => WithLp.toLp 2 (fun i => wFun k (e.symm i))
      refine ⟨u, ?_, ?_, ?_⟩
      · intro k
        have h0_mem : u 0 - (1 / 2 : ℝ) • v ∈ D4 := by
          let ζ : Fin 4 → ℤ := ![-q0, -s - q1, -q2, -q3]
          refine ⟨fun i => ζ (e.symm i), ?_, ?_⟩
          · intro i
            simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hz i]
            have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
            generalize e.symm i = j at hi ⊢
            subst hi
            fin_cases j <;> simp [wFun, ζ, b, hq0, hq1, hq2, hq3] <;> ring
          · rw [Equiv.sum_comp e.symm ζ, Fin.sum_univ_four]
            rcases hs_even with ⟨m, hm⟩
            exact ⟨-m, by simp [ζ]; omega⟩
        have hdiff : u k - u 0 ∈ D4 := by
          let δ : Fin 4 → Fin 4 → ℤ := fun k =>
            match k.val with
            | 0 => ![0, 0, 0, 0]
            | 1 => ![-1, 0, 1, 0]
            | 2 => ![-1, 0, -1, 0]
            | _ => ![-1, 0, 0, 1]
          refine ⟨fun i => δ k (e.symm i), ?_, ?_⟩
          · intro i
            simp only [u, PiLp.sub_apply]
            generalize e.symm i = j
            fin_cases k <;> fin_cases j <;> simp [wFun, δ] <;> ring
          · rw [Equiv.sum_comp e.symm (δ k), Fin.sum_univ_four]
            fin_cases k <;> simp [δ]
        have heq : u k - (1 / 2 : ℝ) • v = (u k - u 0) + (u 0 - (1 / 2 : ℝ) • v) := by abel
        rw [heq]
        exact add_mem_Dj hdiff h0_mem
      · intro k
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsum : (∑ i : Fin 4, (u k i) ^ 2) = ∑ j : Fin 4, (wFun k j) ^ 2 := by
          simpa [u] using Equiv.sum_comp e.symm (fun j => (wFun k j) ^ 2)
        rw [hsum, Fin.sum_univ_four]
        fin_cases k <;> simp [wFun] <;> nlinarith
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have hcoord : ∀ j : Fin 4, ∑ k : Fin 4, g k * wFun k j = 0 := by
          intro j
          have hj := congrArg (fun x : E4 => x (e j)) hg
          simpa [u, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hj
        have c0 := hcoord 0; have c1 := hcoord 1; have c2 := hcoord 2; have c3 := hcoord 3
        rw [Fin.sum_univ_four] at c0 c1 c2 c3
        simp [wFun] at c0 c1 c2 c3
        have hg3 : g 3 = 0 := by linarith
        have hg12 : g 1 = g 2 := by linarith
        have hsum_b : (g 0 + g 1 + g 2 + g 3) * b = 0 := by linarith
        have hsum0 : g 0 + g 1 + g 2 + g 3 = 0 := (mul_eq_zero.mp hsum_b).resolve_right hb_ne
        intro k
        fin_cases k <;> simp <;> linarith

/-- Part 1, §I.2: Nearest-integer rounding with parity correction proves that `D₄` has covering
radius at most `1`. -/
theorem part1_D4_covering_radius_le_one : HasCoveringRadiusLe D4 1 := by
  intro x
  let n : Fin 4 → ℤ := fun i => round (x i)
  let e : Fin 4 → ℝ := fun i => x i - (n i : ℝ)
  have he_le : ∀ i, |e i| ≤ 1 / 2 := fun i => abs_sub_round (x i)
  by_cases hpar : Even (∑ i : Fin 4, n i)
  · refine ⟨WithLp.toLp 2 (fun i => (n i : ℝ)), ⟨n, fun _ => rfl, hpar⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖x - WithLp.toLp 2 (fun i => (n i : ℝ))‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_E4]
      have h0 : (e 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (he_le 0)]
      have h1 : (e 1) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (he_le 1)]
      have h2 : (e 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (he_le 2)]
      have h3 : (e 3) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp (he_le 3)]
      change e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 ≤ 1 ^ 2
      linarith
    nlinarith [norm_nonneg (x - WithLp.toLp 2 (fun i => (n i : ℝ)))]
  · -- Pick index i₀ maximizing |e i|.
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |e i|)
      ⟨0, Finset.mem_univ 0⟩
    let δ : ℤ := if 0 ≤ e i₀ then 1 else -1
    let n' : Fin 4 → ℤ := fun i => if i = i₀ then n i + δ else n i
    have hpar' : Even (∑ i : Fin 4, n' i) := by
      have hodd : Odd (∑ i : Fin 4, n i) := Int.not_even_iff_odd.mp hpar
      have hsum : ∑ i : Fin 4, n' i = (∑ i : Fin 4, n i) + δ := by
        have : ∀ i : Fin 4, n' i = n i + (if i = i₀ then δ else 0) := by
          intro i; simp only [n']; split_ifs <;> ring
        simp_rw [this, Finset.sum_add_distrib]
        simp
      rw [hsum]
      rcases hodd with ⟨m, hm⟩
      by_cases h0 : 0 ≤ e i₀
      · simp only [δ, h0, ite_true]; exact ⟨m + 1, by omega⟩
      · simp only [δ, h0, ite_false]; exact ⟨m, by omega⟩
    refine ⟨WithLp.toLp 2 (fun i => (n' i : ℝ)), ⟨n', fun _ => rfl, hpar'⟩, ?_⟩
    rw [dist_eq_norm]
    set t := |e i₀|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht_le : t ≤ 1 / 2 := he_le i₀
    have hsq_i0 : (x i₀ - (n' i₀ : ℝ)) ^ 2 = (1 - t) ^ 2 := by
      simp only [n', ite_true]
      by_cases h0 : 0 ≤ e i₀
      · simp only [δ, h0, ite_true, t, abs_of_nonneg h0, e]
        push_cast; ring
      · simp only [δ, h0, ite_false, t, abs_of_neg (lt_of_not_ge h0), e]
        push_cast; ring
    have hsq_other : ∀ i, i ≠ i₀ → (x i - (n' i : ℝ)) ^ 2 ≤ t ^ 2 := by
      intro i hi
      simp only [n', hi, ite_false]
      have hle : |e i| ≤ t := hi₀ i (Finset.mem_univ i)
      change (e i) ^ 2 ≤ t ^ 2
      nlinarith [abs_le.mp hle, sq_abs (e i)]
    have hsq : ‖x - WithLp.toLp 2 (fun i => (n' i : ℝ))‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.sub_apply]
      have hsplit : (∑ i : Fin 4, (x i - (n' i : ℝ)) ^ 2) =
          (x i₀ - (n' i₀ : ℝ)) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (x i - (n' i : ℝ)) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      rw [hsplit, hsq_i0]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (x i - (n' i : ℝ)) ^ 2 ≤ 3 * t ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase i₀, (x i - (n' i : ℝ)) ^ 2
            ≤ ∑ _i ∈ Finset.univ.erase i₀, t ^ 2 :=
              Finset.sum_le_sum fun i hi => hsq_other i (Finset.ne_of_mem_erase hi)
          _ = 3 * t ^ 2 := by simp [Finset.card_erase_of_mem]
      -- 3t^2 + (1 - t)^2 = 4t^2 - 2t + 1 = 1 - 2t(1 - 2t) ≤ 1 for 0 ≤ t ≤ 1/2.
      nlinarith
    nlinarith [norm_nonneg (x - WithLp.toLp 2 (fun i => (n' i : ℝ)))]

/-- Part 1, §I.2: `D₄ / √2` has covering radius at most `1 / √2 < 1`, so translates of the open
unit ball by `D₄ / √2` cover `ℝ⁴`. -/
theorem part1_D4_div_sqrt2_covering_radius_lt_one :
    ∀ x : E4, ∃ h ∈ ((1 / Real.sqrt 2 : ℝ) • D4), dist x h < 1 := by
  intro x
  obtain ⟨y, hy, hdy⟩ := part1_D4_covering_radius_le_one ((Real.sqrt 2 : ℝ) • x)
  refine ⟨(1 / Real.sqrt 2 : ℝ) • y, Set.smul_mem_smul_set hy, ?_⟩
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h1 : x - (1 / Real.sqrt 2 : ℝ) • y =
      (1 / Real.sqrt 2 : ℝ) • ((Real.sqrt 2 : ℝ) • x - y) := by
    rw [smul_sub, smul_smul]
    field_simp
    simp
  rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [dist_eq_norm] at hdy
  have hlt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hs]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc (1 / Real.sqrt 2) * ‖(Real.sqrt 2 : ℝ) • x - y‖
      ≤ (1 / Real.sqrt 2) * 1 := mul_le_mul_of_nonneg_left hdy (by positivity)
    _ < 1 := by linarith

/-! ## Section I.3: Three-dimensional section short pair and area bound -/

/-- Part 1, §I.3: In a three-dimensional section lattice `K` of covolume `1/4`, if the shortest
nonzero vector `s` has length `a = |s|` satisfying `2a ≥ √3 / 2` (from constant label `2s`)
and the lifted shortest perpendicular vector `q` has `a² ≤ |q|² ≤ 1/(2√3 a) + a²/4`,
then `a < √3/2`, `|q|² < 3/4` (so `q` is also short), and the two constant labels `2s, s - q`
span squared area `4 |s ∧ q|² ≤ 2a / √3 < 1 < 25/16`. -/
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
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_ge : Real.sqrt 3 / 4 ≤ a := by linarith
  have ha3 : a ^ 3 ≤ 2 / (3 * Real.sqrt 3) := by
    have h1 : (3 / 4 : ℝ) * a ^ 2 ≤ 1 / (2 * Real.sqrt 3 * a) := by linarith
    have h2 : (3 / 4 : ℝ) * a ^ 2 * (2 * Real.sqrt 3 * a) ≤ 1 := by
      have hpos : 0 < 2 * Real.sqrt 3 * a := by positivity
      calc (3 / 4 : ℝ) * a ^ 2 * (2 * Real.sqrt 3 * a)
          ≤ 1 / (2 * Real.sqrt 3 * a) * (2 * Real.sqrt 3 * a) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := by field_simp
    have h3 : (3 * Real.sqrt 3) * a ^ 3 ≤ 2 := by linarith
    have hpos2 : 0 < 3 * Real.sqrt 3 := by positivity
    rw [le_div_iff₀ hpos2]
    linarith
  have ha_lt : a < Real.sqrt 3 / 2 := by
    by_contra hge
    push Not at hge
    have hcube : (Real.sqrt 3 / 2) ^ 3 ≤ a ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    have hval : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
      calc (Real.sqrt 3 / 2) ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 / 8 := by ring
        _ = 3 * Real.sqrt 3 / 8 := by rw [hs3_sq]
    have hcontra : 3 * Real.sqrt 3 / 8 ≤ 2 / (3 * Real.sqrt 3) := by linarith
    have hpos2 : 0 < 3 * Real.sqrt 3 := by positivity
    have hmul : (3 * Real.sqrt 3 / 8) * (3 * Real.sqrt 3) ≤ 2 := by
      calc (3 * Real.sqrt 3 / 8) * (3 * Real.sqrt 3)
          ≤ 2 / (3 * Real.sqrt 3) * (3 * Real.sqrt 3) :=
            mul_le_mul_of_nonneg_right hcontra hpos2.le
        _ = 2 := by field_simp
    have h27 : (3 * Real.sqrt 3 / 8) * (3 * Real.sqrt 3) = 27 / 8 := by
      calc (3 * Real.sqrt 3 / 8) * (3 * Real.sqrt 3)
          = 9 * Real.sqrt 3 ^ 2 / 8 := by ring
        _ = 27 / 8 := by rw [hs3_sq]; norm_num
    linarith
  have hq_lt : q_sq < 3 / 4 := by
    -- f(a) = 1/(2√3 a) + a^2/4 < 3/4 on [√3/4, √3/2] because
    -- 1/(2√3 a) + a^2/4 - 3/4 = (a^3 - 3a + 2/√3)/(4a)
    -- = (a - √3/2)(a^2 + (√3/2)a - 9/4) ... wait: directly check a^3 + 2/√3 < 3a!
    -- Indeed 3a - a^3 - 2/√3 is concave on [√3/4, √3/2]; verify directly by factoring!
    have hbound : 1 / (2 * Real.sqrt 3 * a) + a ^ 2 / 4 < 3 / 4 := by
      have hpos : 0 < 2 * Real.sqrt 3 * a := by positivity
      -- Multiply by 4 * 2 * √3 * a = 8 √3 a > 0:
      -- Equivalent to 4 + 2 √3 a^3 < 6 √3 a, i.e., 2 + √3 a^3 < 3 √3 a.
      -- Write u = a / √3 ∈ [1/4, 1/2], then a = √3 u, so
      -- 2 + 9 u^3 < 9 u ↔ 9 u (1 - u^2) > 2.
      -- On [1/4, 1/2], u (1 - u^2) ≥ min(1/4 * 15/16, 1/2 * 3/4) = 15/64,
      -- and 9 * 15 / 64 = 135/64 > 2!
      set u := a / Real.sqrt 3
      have hu_eq : a = Real.sqrt 3 * u := by dsimp [u]; field_simp [hs3.ne']
      have hu_lo : 1 / 4 ≤ u := by
        rw [le_div_iff₀ hs3]; linarith
      have hu_hi : u ≤ 1 / 2 := by
        rw [div_le_iff₀ hs3]; linarith
      have hcubic : (2 : ℝ) < 9 * u * (1 - u ^ 2) := by
        have hpoly : 9 * u * (1 - u ^ 2) - 2 =
            7 / 64 + (81 / 16) * (u - 1 / 4) +
            9 * (u - 1 / 4) * (1 / 2 - u) * (u + 3 / 4) := by ring
        have hp1 : 0 ≤ (81 / 16 : ℝ) * (u - 1 / 4) := by nlinarith
        have hp2 : 0 ≤ 9 * (u - 1 / 4) * (1 / 2 - u) * (u + 3 / 4) :=
          mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by linarith)
        linarith
      have hkey : 2 + Real.sqrt 3 * a ^ 3 < 3 * Real.sqrt 3 * a := by
        rw [hu_eq]
        have h1 : Real.sqrt 3 * (Real.sqrt 3 * u) ^ 3 = 9 * u ^ 3 := by
          calc Real.sqrt 3 * (Real.sqrt 3 * u) ^ 3
              = (Real.sqrt 3 ^ 2) ^ 2 * u ^ 3 := by ring
            _ = 9 * u ^ 3 := by rw [hs3_sq]; norm_num
        have h2 : 3 * Real.sqrt 3 * (Real.sqrt 3 * u) = 9 * u := by
          calc 3 * Real.sqrt 3 * (Real.sqrt 3 * u)
              = 3 * Real.sqrt 3 ^ 2 * u := by ring
            _ = 9 * u := by rw [hs3_sq]; norm_num
        rw [h1, h2]
        linarith
      have hmul : (1 / (2 * Real.sqrt 3 * a) + a ^ 2 / 4) * (2 * Real.sqrt 3 * a) <
          (3 / 4) * (2 * Real.sqrt 3 * a) := by
        have hL : (1 / (2 * Real.sqrt 3 * a) + a ^ 2 / 4) * (2 * Real.sqrt 3 * a) =
            1 + Real.sqrt 3 * a ^ 3 / 2 := by field_simp; ring
        rw [hL]
        linarith
      exact lt_of_mul_lt_mul_right hmul hpos.le
    linarith
  have harea_le : 4 * (a ^ 2 * perp_sq) ≤ 2 * a / Real.sqrt 3 := by
    calc 4 * (a ^ 2 * perp_sq)
        ≤ 4 * (a ^ 2 * (1 / (2 * Real.sqrt 3 * a))) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hperp (sq_nonneg a)
          · norm_num
      _ = 2 * a / Real.sqrt 3 := by field_simp; ring
  have harea_lt : 2 * a / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3]
    linarith
  exact ⟨ha_ge, ha3, ha_lt, hq_lt, harea_le, harea_lt⟩

/-- Part 1, §I.4 (Periodic section of arbitrary population `2m`): a rank-3 lattice of covolume
`4m` combined with a coset of an order-`m` subgroup modulo the lattice gives a sub-lattice
translate of covolume `(4m) / m = 4`, reducing to Part 1, Theorem 1. -/
theorem part1_periodic_section_2m_covolume {m : ℕ} (hm : 0 < m) {V : ℝ}
    (hV : V ≤ 4 * (m : ℝ)) : V / (m : ℝ) ≤ 4 := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm']
  exact hV

/-- Part 1, §I (Self-duality of `D₄ / √2` via `Q₀`):
The dual lattice `D₄*` equals `Q₀ (D₄ / √2)`, equivalently `v ∈ dualSet D4` iff there exists
`x ∈ D4` such that `v = (1 / √2) • Q₀ x`. -/
theorem part1_D4_dual_eq_Q0_scaled :
    dualSet D4 = {v : E4 | ∃ x ∈ D4, ∀ i : Fin 4, v i = (1 / Real.sqrt 2) * (Q0.mulVec x) i} := by
  have hQ0_coords : ∀ x : E4,
      (1 / Real.sqrt 2) * (Q0.mulVec x) 0 = (x 0 + x 1) / 2 ∧
      (1 / Real.sqrt 2) * (Q0.mulVec x) 1 = (x 0 - x 1) / 2 ∧
      (1 / Real.sqrt 2) * (Q0.mulVec x) 2 = (x 2 + x 3) / 2 ∧
      (1 / Real.sqrt 2) * (Q0.mulVec x) 3 = (x 2 - x 3) / 2 := by
    intro x
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Q0, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    change (1 / √2) * ((1 / √2) * x 0 + (1 / √2) * x 1 + 0 * x 2 + 0 * x 3) = (x 0 + x 1) / 2 ∧
      (1 / √2) * ((1 / √2) * x 0 + -(1 / √2) * x 1 + 0 * x 2 + 0 * x 3) = (x 0 - x 1) / 2 ∧
      (1 / √2) * (0 * x 0 + 0 * x 1 + (1 / √2) * x 2 + (1 / √2) * x 3) = (x 2 + x 3) / 2 ∧
      (1 / √2) * (0 * x 0 + 0 * x 1 + (1 / √2) * x 2 + -(1 / √2) * x 3) = (x 2 - x 3) / 2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hs2_ne]; rw [hs2]; ring)
  ext v
  simp only [Set.mem_ofPred_eq, dualSet]
  constructor
  · intro hv
    -- Test against roots e₀±e₁, e₂±e₃, e₀+e₂ ∈ D₄ to show v₀±v₁, v₂±v₃, v₀+v₂ ∈ ℤ.
    have htest : ∀ z : Fin 4 → ℤ, Even (∑ i, z i) →
        ∃ m : ℤ, v 0 * (z 0 : ℝ) + v 1 * (z 1 : ℝ) + v 2 * (z 2 : ℝ) + v 3 * (z 3 : ℝ) = (m : ℝ) := by
      intro z hz
      let y : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (z i : ℝ))
      have hy : y ∈ D4 := ⟨z, fun i => rfl, hz⟩
      obtain ⟨m, hm⟩ := hv y hy
      refine ⟨m, ?_⟩
      rw [← hm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_four, y, mul_comm]
    obtain ⟨m0, hm0⟩ := htest ![1, 1, 0, 0] (by decide)
    obtain ⟨m1, hm1⟩ := htest ![1, -1, 0, 0] (by decide)
    obtain ⟨m2, hm2⟩ := htest ![0, 0, 1, 1] (by decide)
    obtain ⟨m3, hm3⟩ := htest ![0, 0, 1, -1] (by decide)
    obtain ⟨m02, hm02⟩ := htest ![1, 0, 1, 0] (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm0 hm1 hm2 hm3 hm02
    have h0 : v 0 + v 1 = (m0 : ℝ) := by push_cast at hm0; linarith
    have h1 : v 0 - v 1 = (m1 : ℝ) := by push_cast at hm1; linarith
    have h2 : v 2 + v 3 = (m2 : ℝ) := by push_cast at hm2; linarith
    have h3 : v 2 - v 3 = (m3 : ℝ) := by push_cast at hm3; linarith
    have h02 : v 0 + v 2 = (m02 : ℝ) := by push_cast at hm02; linarith
    have hsum_even : Even (m0 + m1 + m2 + m3) := by
      have hreal : ((m0 + m1 + m2 + m3 : ℤ) : ℝ) = ((2 * m02 : ℤ) : ℝ) := by
        push_cast; linarith
      have hint : m0 + m1 + m2 + m3 = 2 * m02 := by exact_mod_cast hreal
      exact ⟨m02, by omega⟩
    let z : Fin 4 → ℤ := ![m0, m1, m2, m3]
    let x : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i => (z i : ℝ))
    have hx : x ∈ D4 := by
      refine ⟨z, fun i => rfl, ?_⟩
      simpa [Fin.sum_univ_four, z, add_assoc] using hsum_even
    refine ⟨x, hx, ?_⟩
    obtain ⟨c0, c1, c2, c3⟩ := hQ0_coords x
    intro i
    fin_cases i
    · change v 0 = (1 / Real.sqrt 2) * (Q0.mulVec x) 0; rw [c0]
      change v 0 = ((m0 : ℝ) + (m1 : ℝ)) / 2; linarith
    · change v 1 = (1 / Real.sqrt 2) * (Q0.mulVec x) 1; rw [c1]
      change v 1 = ((m0 : ℝ) - (m1 : ℝ)) / 2; linarith
    · change v 2 = (1 / Real.sqrt 2) * (Q0.mulVec x) 2; rw [c2]
      change v 2 = ((m2 : ℝ) + (m3 : ℝ)) / 2; linarith
    · change v 3 = (1 / Real.sqrt 2) * (Q0.mulVec x) 3; rw [c3]
      change v 3 = ((m2 : ℝ) - (m3 : ℝ)) / 2; linarith
  · rintro ⟨x, ⟨zx, hzx, hxeven⟩, hvx⟩ y ⟨zy, hzy, hyeven⟩
    obtain ⟨c0, c1, c2, c3⟩ := hQ0_coords x
    have hv0 : v 0 = ((zx 0 : ℝ) + (zx 1 : ℝ)) / 2 := by rw [hvx 0, c0, hzx 0, hzx 1]
    have hv1 : v 1 = ((zx 0 : ℝ) - (zx 1 : ℝ)) / 2 := by rw [hvx 1, c1, hzx 0, hzx 1]
    have hv2 : v 2 = ((zx 2 : ℝ) + (zx 3 : ℝ)) / 2 := by rw [hvx 2, c2, hzx 2, hzx 3]
    have hv3 : v 3 = ((zx 2 : ℝ) - (zx 3 : ℝ)) / 2 := by rw [hvx 3, c3, hzx 2, hzx 3]
    rw [Fin.sum_univ_four] at hxeven hyeven
    rcases hxeven with ⟨kx, hkx⟩
    rcases hyeven with ⟨ky, hky⟩
    let num : ℤ := (zx 0 + zx 1) * zy 0 + (zx 0 - zx 1) * zy 1 +
      (zx 2 + zx 3) * zy 2 + (zx 2 - zx 3) * zy 3
    have hnum_even : Even num := by
      have hzy01 : zy 0 + zy 1 = 2 * ky - (zy 2 + zy 3) := by omega
      have hdiff : zx 2 + zx 3 - (zx 0 + zx 1) = 2 * (zx 2 + zx 3 - kx) := by omega
      have hmod : num = 2 * ((zx 0 + zx 1) * ky - zx 1 * zy 1 - zx 3 * zy 3 +
          (zx 2 + zx 3 - kx) * (zy 2 + zy 3)) := by
        have hstep : num = (zx 0 + zx 1) * (zy 0 + zy 1) - 2 * zx 1 * zy 1 +
            (zx 2 + zx 3) * (zy 2 + zy 3) - 2 * zx 3 * zy 3 := by dsimp [num]; ring
        rw [hstep, hzy01]
        linear_combination (zy 2 + zy 3) * hdiff
      exact ⟨(zx 0 + zx 1) * ky - zx 1 * zy 1 - zx 3 * zy 3 +
          (zx 2 + zx 3 - kx) * (zy 2 + zy 3), by linarith⟩
    rcases hnum_even with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_four, star_trivial, hzy, hv0, hv1, hv2, hv3]
    have hm_r : (num : ℝ) = 2 * (m : ℝ) := by
      have : num = 2 * m := by omega
      exact_mod_cast this
    dsimp [num] at hm_r
    push_cast at hm_r
    linarith

end D4Rigidity
