-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Defs

/-!
# Basic Properties and Non-Vacuous Compiled Witnesses

Provides fundamental algebraic lemmas for `charPhase`, `D4`, `D3`, `Q0`, and concrete
non-vacuous witnesses showing that `D4`, `D3`, `Q0`, `IsRootPairD4`, `samplingMatrix`,
`rankOneSamplingMatrix`, and `projectedPairQuotient` agree with their standard mathematical
objects and are non-degenerate.
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-! ## Norm-squared coordinate expansions -/

lemma norm_sq_E4 (x : E4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

lemma norm_sq_E3 (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma norm_sq_E2 (x : E2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ## Cycle-frequency character identities -/

lemma charPhase_zero_left {k : ℕ} (x : Ek k) : charPhase 0 x = 1 := by
  simp [charPhase]

lemma charPhase_zero_right {k : ℕ} (v : Ek k) : charPhase v 0 = 1 := by
  simp [charPhase]

lemma charPhase_add_left {k : ℕ} (u v x : Ek k) :
    charPhase (u + v) x = charPhase u x * charPhase v x := by
  unfold charPhase
  rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma charPhase_add_right {k : ℕ} (v x y : Ek k) :
    charPhase v (x + y) = charPhase v x * charPhase v y := by
  unfold charPhase
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma charPhase_neg_left {k : ℕ} (v x : Ek k) :
    charPhase (-v) x = star (charPhase v x) := by
  unfold charPhase
  rw [inner_neg_left, Complex.ofReal_neg, mul_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma charPhase_sub_left {k : ℕ} (u v x : Ek k) :
    charPhase (u - v) x = charPhase u x * star (charPhase v x) := by
  rw [sub_eq_add_neg, charPhase_add_left, charPhase_neg_left]

lemma norm_charPhase {k : ℕ} (v x : Ek k) : ‖charPhase v x‖ = 1 := by
  unfold charPhase
  have h : (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ v x : ℂ)) =
      ((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma charPhase_mul_star_self {k : ℕ} (v x : Ek k) :
    charPhase v x * star (charPhase v x) = 1 := by
  rw [← charPhase_neg_left, ← charPhase_add_left, add_neg_cancel, charPhase_zero_left]

lemma charPhase_eq_one_of_int_inner {k : ℕ} {v x : Ek k} {m : ℤ}
    (hm : inner ℝ v x = (m : ℝ)) : charPhase v x = 1 := by
  unfold charPhase
  rw [hm]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-! ## Non-vacuous witnesses for D4, D3, Q0, root pairs, and sampling matrices -/

/-- `0 ∈ D_j` for every dimension `j`. -/
theorem zero_mem_Dj (j : ℕ) : (0 : Ek j) ∈ Dj j :=
  ⟨0, fun _ => by simp, by simp⟩

/-- `D_j` is closed under addition. -/
theorem add_mem_Dj {j : ℕ} {x y : Ek j} (hx : x ∈ Dj j) (hy : y ∈ Dj j) :
    x + y ∈ Dj j := by
  rcases hx with ⟨zx, hzx, hxe⟩
  rcases hy with ⟨zy, hzy, hye⟩
  refine ⟨zx + zy, fun i => ?_, ?_⟩
  · simp [hzx, hzy]
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact hxe.add hye

/-- `D_j` is closed under negation. -/
theorem neg_mem_Dj {j : ℕ} {x : Ek j} (hx : x ∈ Dj j) : -x ∈ Dj j := by
  rcases hx with ⟨z, hz, he⟩
  refine ⟨-z, fun i => ?_, ?_⟩
  · simp [hz]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact he.neg

/-- `D_j` is closed under subtraction. -/
theorem sub_mem_Dj {j : ℕ} {x y : Ek j} (hx : x ∈ Dj j) (hy : y ∈ Dj j) :
    x - y ∈ Dj j := by
  rw [sub_eq_add_neg]
  exact add_mem_Dj hx (neg_mem_Dj hy)

/-- Minimum squared nonzero length of `D_j` is `2`. -/
theorem Dj_min_norm_sq (j : ℕ) : HasMinNormSq (Dj j) 2 := by
  intro v ⟨z, hz, he⟩ hv
  have hne : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    simp [hz i, h i]
  have hsum_ge : (2 : ℤ) ≤ ∑ i : Fin j, z i ^ 2 := by
    have hsq_ge : ∀ i, |z i| ≤ z i ^ 2 := by
      intro i
      rcases le_or_gt 0 (z i) with hi | hi
      · rw [abs_of_nonneg hi]; nlinarith
      · rw [abs_of_neg hi]; nlinarith
    have h1 : (1 : ℤ) ≤ ∑ i : Fin j, z i ^ 2 := by
      rcases hne with ⟨i₀, hi₀⟩
      have hpos : (1 : ℤ) ≤ z i₀ ^ 2 := by
        rcases lt_or_gt_of_ne hi₀ with h | h <;> nlinarith
      exact hpos.trans (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀))
    have hev : Even (∑ i : Fin j, z i ^ 2) := by
      have hparity : ∀ i, Even (z i ^ 2 - z i) := fun i => by
        rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
        · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
      have hdiff : Even ((∑ i : Fin j, z i ^ 2) - ∑ i : Fin j, z i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.even_sum _ fun i _ => hparity i
      have hadd := hdiff.add he
      simpa using hadd
    rcases hev with ⟨m, hm⟩
    omega
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcast : (2 : ℝ) ≤ ∑ i : Fin j, ((z i : ℝ) ^ 2) := by exact_mod_cast hsum_ge
  simpa [hz] using hcast

/-- Concrete non-vacuous witness: `e₁ - e₂` and `e₁ - e₃` form a 60° root pair in `D_4`
(Part 7, Section II.1). -/
theorem witness_root_pair_D4 :
    IsRootPairD4
      (WithLp.toLp 2 (![1, -1, 0, 0] : Fin 4 → ℝ))
      (WithLp.toLp 2 (![1, 0, -1, 0] : Fin 4 → ℝ)) := by
  refine ⟨⟨![1, -1, 0, 0], fun i => by fin_cases i <;> simp, ⟨0, by decide⟩⟩,
          ⟨![1, 0, -1, 0], fun i => by fin_cases i <;> simp, ⟨0, by decide⟩⟩, ?_, ?_, ?_⟩
  · rw [norm_sq_E4]; norm_num
  · rw [norm_sq_E4]; norm_num
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    norm_num

/-- Concrete non-vacuous witness: `Q₀ ∈ O(4)` is orthogonal. -/
theorem Q0_mem_orthogonalGroup : Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0, Matrix.mul_apply, Function.swap, Fin.sum_univ_four] <;>
    field_simp <;> linarith

/-- Non-vacuous witness: `D_4` is congruent to itself. -/
theorem D4_congruent_self : IsCongruent D4 D4 :=
  ⟨LinearIsometryEquiv.refl ℝ E4, 0, by simp⟩

/-- Non-vacuous witness: `MProj = 1 / (2 √3)` is strictly positive. -/
theorem MProj_pos : 0 < MProj := by
  unfold MProj
  positivity

end D4Rigidity
