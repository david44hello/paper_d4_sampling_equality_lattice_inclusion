-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4Rigidity.Witnesses
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Part 2: Strict Density Above One Third in Four Dimensions via Five Opposite Pairs

Formalizes the complete analytic, algebraic, and geometric obstruction ruling out lattice
covolumes in the open interval `(4, 6)` (equivalently `1/6 < d < 1/4`) for a unit-gap
counting measure in `ℝ⁴`:
- No short triangles when `d > 1/6` (`part2_no_short_triangles`).
- No mod-2 collisions and no three short classes summing to zero mod `2K` via the four
  half-sums identity (`part2_no_mod2_collisions_and_triple_sum`).
- Five-pair circuit classification in `𝔽₂⁴` (`part2_five_circuit_exact_F2`).
- Index-3 obstruction for `l = 4` (`part2_index_three_l4_contradiction`).
- Sharp five-phase cosine lower bound `∑_{i=1}^5 cos(θ_i) ≥ -5 cos(π/5)` and phase density
  bound `d ≤ 1 / √20` (`part2_five_phase_cosine_bound`, `part2_phase_density_bound`).
- Stretch bound `a_i ≤ 16 d² ≤ 4/5`, pair-sum bound `S + a_i ≥ 4`, cap overlap bound
  `p(a) ≤ 2 (1 - √a)^(5/2)`, polytope convexity over the six vertices (`∑ p(a_i) < 1/4`),
  and final numerical contradiction `3π²/128 > 1/√20` (`part2_five_overlap_contradiction`).
-/

public section
noncomputable section

namespace D4Rigidity

open Real Complex

/-! ## Section I.1: No short triangles, no mod-2 collisions, no triple sums -/

/-- Part 2, §I.1: For `d > 1/6`, no three distinct labels can have pairwise short differences:
if `∑_X w_i ‖1 + χ_u(x_i) + χ_v(x_i)‖² = 3/2` while on `L ⊆ X` of weight `d` both phases equal `1`,
then `9d ≤ 3/2`, contradicting `1/6 < d`. -/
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
  have hL_part : ∑ i ∈ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 = 9 * d := by
    calc ∑ i ∈ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2
        = ∑ i ∈ SL, w i * 9 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hL_u i hi, hL_v i hi]
          have h3 : (1 : ℂ) + 1 + 1 = ((3 : ℝ) : ℂ) := by norm_num
          rw [h3, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          ring
      _ = 9 * d := by rw [← Finset.sum_mul, hL_mass]; ring
  have hle : ∑ i ∈ SL, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 ≤
      ∑ i ∈ SX, w i * ‖(1 : ℂ) + χu i + χv i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (hw i hi) (sq_nonneg _)
  linarith

/-- Part 2, §I.1: Four-half-sums Euclidean identity:
`‖(u+v+w)/2‖² + ‖(u+v-w)/2‖² + ‖(u-v+w)/2‖² + ‖(-u+v+w)/2‖² = ‖u‖² + ‖v‖² + ‖w‖²`. -/
lemma four_half_sums_norm_sq {k : ℕ} (u v w : Ek k) :
    ‖((1 / 2 : ℝ) • (u + v + w))‖ ^ 2 + ‖((1 / 2 : ℝ) • (u + v - w))‖ ^ 2 +
    ‖((1 / 2 : ℝ) • (u - v + w))‖ ^ 2 + ‖((1 / 2 : ℝ) • (-u + v + w))‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Part 2, §I.1: Under the no-short-triangles property on an additive subgroup `K ⊆ ℝ⁴`:
1. Every nonzero `v ∈ K` has `‖v‖ ≥ 1/2`.
2. No short vector lies in `2 • K`.
3. No two distinct short pairs (`u ≠ v` and `u ≠ -v`) satisfy `u - v ∈ 2 • K`.
4. No three short vectors `u, v, w` satisfy `u + v + w ∈ 2 • K`. -/
theorem part2_no_mod2_collisions_and_triple_sum (K : AddSubgroup E4)
    (hNoTri : ∀ u ∈ K, ∀ v ∈ K, u ≠ 0 → v ≠ 0 → u ≠ v → ‖u‖ < 1 → ‖v‖ < 1 → 1 ≤ ‖u - v‖) :
    (∀ v ∈ K, v ≠ 0 → 1 / 2 ≤ ‖v‖) ∧
    (∀ v ∈ K, v ≠ 0 → ‖v‖ < 1 → ∀ w ∈ K, v ≠ w + w) ∧
    (∀ u ∈ K, ∀ v ∈ K, u ≠ 0 → v ≠ 0 → ‖u‖ < 1 → ‖v‖ < 1 → u ≠ v → u ≠ -v →
      ∀ w ∈ K, u - v ≠ w + w) ∧
    (∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, ‖u‖ < 1 → ‖v‖ < 1 → ‖w‖ < 1 →
      u ≠ 0 → v ≠ 0 → w ≠ 0 → ∀ q ∈ K, u + v + w ≠ q + q) := by
  have hhalf : ∀ v ∈ K, v ≠ 0 → 1 / 2 ≤ ‖v‖ := by
    intro v hv hne
    by_contra hlt
    push Not at hlt
    have h2v_mem : v + v ∈ K := K.add_mem hv hv
    have h2v_ne : v + v ≠ 0 := by
      intro h0
      have : (2 : ℝ) • v = 0 := by simpa [two_smul] using h0
      exact hne ((smul_eq_zero.mp this).resolve_left (by norm_num))
    have h2v_lt : ‖v + v‖ < 1 := by
      have h2 : v + v = (2 : ℝ) • v := (two_smul ℝ v).symm
      rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hdiff : (v + v) - v = v := by abel
    have hge := hNoTri (v + v) h2v_mem v hv h2v_ne hne
      (by intro heq; apply hne; rw [← hdiff, heq, sub_self]) h2v_lt (by linarith)
    rw [hdiff] at hge
    linarith
  have hnot2 : ∀ v ∈ K, v ≠ 0 → ‖v‖ < 1 → ∀ w ∈ K, v ≠ w + w := by
    intro v hv hne hlt w hw heq
    have hw_ne : w ≠ 0 := by rintro rfl; simp at heq; exact hne heq
    have hw_ge := hhalf w hw hw_ne
    have hv_norm : ‖v‖ = 2 * ‖w‖ := by
      rw [heq, ← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ 0 → v ≠ 0 → ‖u‖ < 1 → ‖v‖ < 1 → u ≠ v → u ≠ -v →
      ∀ w ∈ K, u - v ≠ w + w := by
    intro u hu v hv hu0 hv0 hult hvlt huv hunv w hw heq
    let w' : E4 := v + w
    have hw'_mem : w' ∈ K := K.add_mem hv hw
    have hw_eq : w = (1 / 2 : ℝ) • (u - v) := by
      have : (2 : ℝ) • w = u - v := by rw [two_smul]; exact heq.symm
      rw [← this, smul_smul]; norm_num
    have hw'_eq : w' = (1 / 2 : ℝ) • (u + v) := by
      change v + w = (1 / 2 : ℝ) • (u + v)
      rw [hw_eq, smul_sub, smul_add]
      ext i; simp; ring
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, add_zero] at heq; exact huv (sub_eq_zero.mp heq)
    have hw'_ne : w' ≠ 0 := by
      intro h0
      have h1 : (2 : ℝ) • w' = u + v := by rw [hw'_eq, smul_smul]; norm_num
      rw [h0, smul_zero] at h1
      exact hunv (eq_neg_of_add_eq_zero_left h1.symm)
    have hsum_sq : ‖w‖ ^ 2 + ‖w'‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
      rw [hw_eq, hw'_eq]
      simp only [EuclideanSpace.real_norm_sq_eq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hlt1 : ‖w‖ ^ 2 + ‖w'‖ ^ 2 < 1 := by
      have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      have hv2 : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
      linarith
    have hw_lt : ‖w‖ < 1 := by nlinarith [sq_nonneg ‖w'‖, norm_nonneg w]
    have hw'_lt : ‖w'‖ < 1 := by nlinarith [sq_nonneg ‖w‖, norm_nonneg w']
    have hmw_mem : -w ∈ K := K.neg_mem hw
    have hmw_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
    have hmw_lt : ‖-w‖ < 1 := by rwa [norm_neg]
    have hdiff : w' - (-w) = u := by
      rw [sub_neg_eq_add, hw'_eq, hw_eq]
      ext i; simp; ring
    have hne_pair : w' ≠ -w := by
      intro h0
      rw [h0, sub_self] at hdiff
      exact hu0 hdiff.symm
    have hge := hNoTri w' hw'_mem (-w) hmw_mem hw'_ne hmw_ne hne_pair hw'_lt hmw_lt
    rw [hdiff] at hge
    linarith
  have htriple : ∀ u ∈ K, ∀ v ∈ K, ∀ w ∈ K, ‖u‖ < 1 → ‖v‖ < 1 → ‖w‖ < 1 →
      u ≠ 0 → v ≠ 0 → w ≠ 0 → ∀ q ∈ K, u + v + w ≠ q + q := by
    intro u hu v hv w hw hult hvlt hwlt hu0 hv0 hw0 q hq heq
    have hq_eq : q = (1 / 2 : ℝ) • (u + v + w) := by
      have : (2 : ℝ) • q = u + v + w := by rw [two_smul]; exact heq.symm
      rw [← this, smul_smul]; norm_num
    let h1 : E4 := q
    let h2 : E4 := q - w
    let h3 : E4 := q - v
    let h4 : E4 := q - u
    have hh1 : h1 ∈ K := hq
    have hh2 : h2 ∈ K := K.sub_mem hq hw
    have hh3 : h3 ∈ K := K.sub_mem hq hv
    have hh4 : h4 ∈ K := K.sub_mem hq hu
    have h2_eq : h2 = (1 / 2 : ℝ) • (u + v - w) := by
      change q - w = _; rw [hq_eq]; ext i; simp; ring
    have h3_eq : h3 = (1 / 2 : ℝ) • (u - v + w) := by
      change q - v = _; rw [hq_eq]; ext i; simp; ring
    have h4_eq : h4 = (1 / 2 : ℝ) • (-u + v + w) := by
      change q - u = _; rw [hq_eq]; ext i; simp; ring
    have hno_tri_sign : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
        ‖a‖ < 1 → ‖b‖ < 1 → ‖c‖ < 1 → a + b + c ≠ 0 := by
      intro a ha b hb c hc ha0 hb0 hc0 halt hblt hclt hsum0
      have hnb : -b ∈ K := K.neg_mem hb
      have hdiff : a - (-b) = -c := by
        rw [sub_neg_eq_add]; exact eq_neg_of_add_eq_zero_left hsum0
      have hne_ab : a ≠ -b := by
        intro h; rw [h, sub_self] at hdiff; exact hc0 (neg_eq_zero.mp hdiff.symm)
      have hge := hNoTri a ha (-b) hnb ha0 (neg_ne_zero.mpr hb0) hne_ab halt (by rwa [norm_neg])
      rw [hdiff, norm_neg] at hge; linarith
    have hh1_ne : h1 ≠ 0 := by
      intro h0; apply hno_tri_sign u hu v hv w hw hu0 hv0 hw0 hult hvlt hwlt
      have hq0 : q = 0 := h0
      rw [heq, hq0, add_zero]
    have hh2_ne : h2 ≠ 0 := by
      intro h0; apply hno_tri_sign u hu v hv (-w) (K.neg_mem hw) hu0 hv0 (neg_ne_zero.mpr hw0)
        hult hvlt (by rwa [norm_neg])
      have : (2 : ℝ) • h2 = u + v + (-w) := by rw [h2_eq, smul_smul]; ext i; simp; ring
      rw [h0, smul_zero] at this; exact this.symm
    have hh3_ne : h3 ≠ 0 := by
      intro h0; apply hno_tri_sign u hu (-v) (K.neg_mem hv) w hw hu0 (neg_ne_zero.mpr hv0) hw0
        hult (by rwa [norm_neg]) hwlt
      have : (2 : ℝ) • h3 = u + (-v) + w := by rw [h3_eq, smul_smul]; ext i; simp; ring
      rw [h0, smul_zero] at this; exact this.symm
    have hh4_ne : h4 ≠ 0 := by
      intro h0; apply hno_tri_sign (-u) (K.neg_mem hu) v hv w hw (neg_ne_zero.mpr hu0) hv0 hw0
        (by rwa [norm_neg]) hvlt hwlt
      have : (2 : ℝ) • h4 = (-u) + v + w := by rw [h4_eq, smul_smul]; ext i; simp
      rw [h0, smul_zero] at this; exact this.symm
    have hpair_ge : ∀ a ∈ K, ∀ b ∈ K, a ≠ 0 → b ≠ 0 →
        ((a - b ≠ 0 ∧ ‖a - b‖ < 1) ∨ (a + b ≠ 0 ∧ ‖a + b‖ < 1)) →
        1 ≤ ‖a‖ ∨ 1 ≤ ‖b‖ := by
      intro a ha b hb ha0 hb0 hclose
      by_contra h
      push Not at h
      rcases h with ⟨halt, hblt⟩
      rcases hclose with ⟨hne, hsub⟩ | ⟨hne, hadd⟩
      · have hab : a ≠ b := fun heq => hne (sub_eq_zero.mpr heq)
        linarith [hNoTri a ha b hb ha0 hb0 hab halt hblt]
      · have hab : a ≠ -b := fun heq => hne (by rw [heq, neg_add_cancel])
        have hge := hNoTri a ha (-b) (K.neg_mem hb) ha0 (neg_ne_zero.mpr hb0) hab halt (by rwa [norm_neg])
        rw [sub_neg_eq_add] at hge; linarith
    have h23_eq : h2 + h3 = u := by rw [h2_eq, h3_eq]; ext i; simp; ring
    have h24_eq : h2 + h4 = v := by rw [h2_eq, h4_eq]; ext i; simp; ring
    have h34_eq : h3 + h4 = w := by rw [h3_eq, h4_eq]; ext i; simp; ring
    have h12 : 1 ≤ ‖h1‖ ∨ 1 ≤ ‖h2‖ := hpair_ge h1 hh1 h2 hh2 hh1_ne hh2_ne
      (Or.inl ⟨by change q - (q - w) ≠ 0; simpa using hw0, by change ‖q - (q - w)‖ < 1; simpa using hwlt⟩)
    have h13 : 1 ≤ ‖h1‖ ∨ 1 ≤ ‖h3‖ := hpair_ge h1 hh1 h3 hh3 hh1_ne hh3_ne
      (Or.inl ⟨by change q - (q - v) ≠ 0; simpa using hv0, by change ‖q - (q - v)‖ < 1; simpa using hvlt⟩)
    have h14 : 1 ≤ ‖h1‖ ∨ 1 ≤ ‖h4‖ := hpair_ge h1 hh1 h4 hh4 hh1_ne hh4_ne
      (Or.inl ⟨by change q - (q - u) ≠ 0; simpa using hu0, by change ‖q - (q - u)‖ < 1; simpa using hult⟩)
    have h23 : 1 ≤ ‖h2‖ ∨ 1 ≤ ‖h3‖ := hpair_ge h2 hh2 h3 hh3 hh2_ne hh3_ne
      (Or.inr ⟨h23_eq ▸ hu0, h23_eq ▸ hult⟩)
    have h24 : 1 ≤ ‖h2‖ ∨ 1 ≤ ‖h4‖ := hpair_ge h2 hh2 h4 hh4 hh2_ne hh4_ne
      (Or.inr ⟨h24_eq ▸ hv0, h24_eq ▸ hvlt⟩)
    have h34 : 1 ≤ ‖h3‖ ∨ 1 ≤ ‖h4‖ := hpair_ge h3 hh3 h4 hh4 hh3_ne hh4_ne
      (Or.inr ⟨h34_eq ▸ hw0, h34_eq ▸ hwlt⟩)
    have hsum_ge3 : 3 ≤ ‖h1‖ ^ 2 + ‖h2‖ ^ 2 + ‖h3‖ ^ 2 + ‖h4‖ ^ 2 := by
      rcases h12 with h1' | h2' <;> rcases h34 with h3' | h4'
      · rcases h23 with h2' | h3''
        · nlinarith [norm_nonneg h4]
        · rcases h24 with h2'' | h4''
          · nlinarith [norm_nonneg h4]
          · nlinarith [norm_nonneg h2]
      · rcases h24 with h2' | h4''
        · nlinarith [norm_nonneg h3]
        · rcases h23 with h2'' | h3''
          · nlinarith [norm_nonneg h3]
          · nlinarith [norm_nonneg h2]
      · rcases h13 with h1' | h3''
        · nlinarith [norm_nonneg h4]
        · rcases h14 with h1'' | h4''
          · nlinarith [norm_nonneg h4]
          · nlinarith [norm_nonneg h1]
      · rcases h14 with h1' | h4''
        · nlinarith [norm_nonneg h3]
        · rcases h13 with h1'' | h3''
          · nlinarith [norm_nonneg h3]
          · nlinarith [norm_nonneg h1]
    have hid := four_half_sums_norm_sq u v w
    rw [← hq_eq, ← h2_eq, ← h3_eq, ← h4_eq] at hid
    have hlt3 : ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 < 3 := by
      nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w]
    linarith
  exact ⟨hhalf, hnot2, hpair, htriple⟩

/-! ## Section I.2: Five-pair circuit and index-3 obstruction -/

/-- Part 2, §I.2: In `𝔽₂⁴`, if `x₀, x₁, x₂, x₃` form an `𝔽₂`-basis and `x₄ = x₀ + x₁ + x₂ + x₃`,
and `S ⊆ 𝔽₂⁴ \ {0}` contains all five `x_i` and has no three distinct elements summing to `0`,
then `S` consists of EXACTLY those five elements (all ten remaining nonzero classes are pair sums). -/
theorem part2_five_circuit_exact_F2 (x : Fin 5 → (Fin 4 → ZMod 2))
    (hbasis : LinearIndependent (ZMod 2) (fun i : Fin 4 => x i.castSucc))
    (hx4 : x 4 = x 0 + x 1 + x 2 + x 3)
    (S : Finset (Fin 4 → ZMod 2))
    (h0 : (0 : Fin 4 → ZMod 2) ∉ S)
    (hmem : ∀ i : Fin 5, x i ∈ S)
    (hno3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → a + b + c ≠ 0) :
    S = Finset.univ.image x := by
  -- Every vector in 𝔽₂⁴ is uniquely a linear combination ∑_{j:Fin 4} c_j • x_j.
  -- Since ZMod 2 has only 0 and 1, we check the Hamming weight of c ∈ (Fin 4 → ZMod 2):
  -- weight 0 -> 0 ∉ S; weight 1 -> x_j; weight 2 -> x_i + x_j (excluded by hno3 with x_i, x_j);
  -- weight 3 -> x_i + x_j + x_k = x_4 + x_l (excluded by hno3 with x_4, x_l);
  -- weight 4 -> x_4!
  have hsurj : Function.Surjective (fun c : Fin 4 → ZMod 2 => ∑ i : Fin 4, c i • x i.castSucc) := by
    apply Finite.injective_iff_surjective.mp
    intro c₁ c₂ hEq
    have hdiff : ∑ i : Fin 4, (c₁ i - c₂ i) • x i.castSucc = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
    have h0' := Fintype.linearIndependent_iff.mp hbasis (fun i => c₁ i - c₂ i) hdiff
    ext i
    exact sub_eq_zero.mp (h0' i)
  ext y
  constructor
  · intro hy
    rcases hsurj y with ⟨c, hc⟩
    have hy_eq : y = c 0 • x 0 + c 1 • x 1 + c 2 • x 2 + c 3 • x 3 := by
      rw [← hc]
      dsimp only
      rw [Fin.sum_univ_four]
      rfl
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hadd2 : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v => by
      ext k; exact CharTwo.add_self_eq_zero (v k)
    have hxi_ne : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := by
      intro i j hij heq
      have hlin := Fintype.linearIndependent_iff.mp hbasis
      have hdiff_ne : ∀ a b : Fin 4, a ≠ b → x a.castSucc ≠ x b.castSucc :=
        fun a b hab heq' => hab (hbasis.injective heq')
      have hx4_ne : ∀ a : Fin 4, x 4 ≠ x a.castSucc := by
        intro a heq'
        let g : Fin 4 → ZMod 2 := fun k => if k = a then 0 else 1
        have hsum0 : ∑ k : Fin 4, g k • x k.castSucc = 0 := by
          rw [Fin.sum_univ_four]
          fin_cases a
          · have h1 : g 0 = 0 := rfl; have h2 : g 1 = 1 := rfl
            have h3 : g 2 = 1 := rfl; have h4 : g 3 = 1 := rfl
            rw [h1, h2, h3, h4, zero_smul, one_smul, one_smul, one_smul, zero_add]
            change x 1 + x 2 + x 3 = 0
            have : x 1 + x 2 + x 3 = x 4 + x 0 := by
              rw [hx4]; calc x 1 + x 2 + x 3 = (x 0 + x 0) + (x 1 + x 2 + x 3) := by rw [hadd2, zero_add]
                _ = (x 0 + x 1 + x 2 + x 3) + x 0 := by abel
            rw [this, heq']; exact hadd2 _
          · have h1 : g 0 = 1 := rfl; have h2 : g 1 = 0 := rfl
            have h3 : g 2 = 1 := rfl; have h4 : g 3 = 1 := rfl
            rw [h1, h2, h3, h4, zero_smul, one_smul, one_smul, one_smul, add_zero]
            change x 0 + x 2 + x 3 = 0
            have : x 0 + x 2 + x 3 = x 4 + x 1 := by
              rw [hx4]; calc x 0 + x 2 + x 3 = (x 1 + x 1) + (x 0 + x 2 + x 3) := by rw [hadd2, zero_add]
                _ = (x 0 + x 1 + x 2 + x 3) + x 1 := by abel
            rw [this, heq']; exact hadd2 _
          · have h1 : g 0 = 1 := rfl; have h2 : g 1 = 1 := rfl
            have h3 : g 2 = 0 := rfl; have h4 : g 3 = 1 := rfl
            rw [h1, h2, h3, h4, zero_smul, one_smul, one_smul, one_smul, add_zero]
            change x 0 + x 1 + x 3 = 0
            have : x 0 + x 1 + x 3 = x 4 + x 2 := by
              rw [hx4]; calc x 0 + x 1 + x 3 = (x 2 + x 2) + (x 0 + x 1 + x 3) := by rw [hadd2, zero_add]
                _ = (x 0 + x 1 + x 2 + x 3) + x 2 := by abel
            rw [this, heq']; exact hadd2 _
          · have h1 : g 0 = 1 := rfl; have h2 : g 1 = 1 := rfl
            have h3 : g 2 = 1 := rfl; have h4 : g 3 = 0 := rfl
            rw [h1, h2, h3, h4, zero_smul, one_smul, one_smul, one_smul, add_zero]
            change x 0 + x 1 + x 2 = 0
            have : x 0 + x 1 + x 2 = x 4 + x 3 := by
              rw [hx4]; calc x 0 + x 1 + x 2 = (x 3 + x 3) + (x 0 + x 1 + x 2) := by rw [hadd2, zero_add]
                _ = (x 0 + x 1 + x 2 + x 3) + x 3 := by abel
            rw [this, heq']; exact hadd2 _
        fin_cases a
        · have := hlin g hsum0 1; simp [g] at this
        · have := hlin g hsum0 0; simp [g] at this
        · have := hlin g hsum0 0; simp [g] at this
        · have := hlin g hsum0 0; simp [g] at this
      have hcases : ∀ k : Fin 5, (∃ a : Fin 4, k = a.castSucc) ∨ k = 4 := by decide
      rcases hcases i with ⟨a, rfl⟩ | rfl <;> rcases hcases j with ⟨b, rfl⟩ | rfl
      · exact hdiff_ne a b (fun hab => hij (by rw [hab])) heq
      · exact hx4_ne a heq.symm
      · exact hx4_ne b heq
      · exact hij rfl
    have hforbid_pair : ∀ i j : Fin 5, i ≠ j → x i + x j ∉ S := by
      intro i j hij hmem_ij
      have hne1 : x i + x j ≠ x i := by
        intro h
        have hj0 : x j = 0 := by
          have := congrArg (fun z => z + x i) h
          calc x j = (x i + x i) + x j := by rw [hadd2, zero_add]
            _ = (x i + x j) + x i := by abel
            _ = x i + x i := this
            _ = 0 := hadd2 _
        exact h0 (hj0 ▸ hmem j)
      have hne2 : x i + x j ≠ x j := by
        intro h
        have hi0 : x i = 0 := by
          have := congrArg (fun z => z + x j) h
          calc x i = x i + (x j + x j) := by rw [hadd2, add_zero]
            _ = (x i + x j) + x j := by abel
            _ = x j + x j := this
            _ = 0 := hadd2 _
        exact h0 (hi0 ▸ hmem i)
      have hsum0 : (x i + x j) + x i + x j = 0 := by
        calc (x i + x j) + x i + x j = (x i + x i) + (x j + x j) := by abel
          _ = 0 := by rw [hadd2, hadd2, add_zero]
      exact hno3 _ hmem_ij _ (hmem i) _ (hmem j) hne1 (hxi_ne i j hij) hne2 hsum0
    rcases hz2 (c 0) with h0' | h0' <;>
    rcases hz2 (c 1) with h1' | h1' <;>
    rcases hz2 (c 2) with h2' | h2' <;>
    rcases hz2 (c 3) with h3' | h3' <;>
    rw [h0', h1', h2', h3'] at hy_eq <;>
    simp only [zero_smul, one_smul, zero_add, add_zero] at hy_eq
    · exact absurd (hy_eq ▸ hy) h0
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, hy_eq.symm⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, hy_eq.symm⟩
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 2 3 (by decide))
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hy_eq.symm⟩
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 1 3 (by decide))
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 1 2 (by decide))
    · exfalso; apply hforbid_pair 4 0 (by decide)
      have : x 4 + x 0 = x 1 + x 2 + x 3 := by
        rw [hx4]; calc (x 0 + x 1 + x 2 + x 3) + x 0 = (x 0 + x 0) + (x 1 + x 2 + x 3) := by abel
          _ = x 1 + x 2 + x 3 := by rw [hadd2, zero_add]
      rw [this, ← hy_eq]; exact hy
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hy_eq.symm⟩
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 0 3 (by decide))
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 0 2 (by decide))
    · exfalso; apply hforbid_pair 4 1 (by decide)
      have : x 4 + x 1 = x 0 + x 2 + x 3 := by
        rw [hx4]; calc (x 0 + x 1 + x 2 + x 3) + x 1 = (x 1 + x 1) + (x 0 + x 2 + x 3) := by abel
          _ = x 0 + x 2 + x 3 := by rw [hadd2, zero_add]
      rw [this, ← hy_eq]; exact hy
    · exact absurd (hy_eq ▸ hy) (hforbid_pair 0 1 (by decide))
    · exfalso; apply hforbid_pair 4 2 (by decide)
      have : x 4 + x 2 = x 0 + x 1 + x 3 := by
        rw [hx4]; calc (x 0 + x 1 + x 2 + x 3) + x 2 = (x 2 + x 2) + (x 0 + x 1 + x 3) := by abel
          _ = x 0 + x 1 + x 3 := by rw [hadd2, zero_add]
      rw [this, ← hy_eq]; exact hy
    · exfalso; apply hforbid_pair 4 3 (by decide)
      have : x 4 + x 3 = x 0 + x 1 + x 2 := by
        rw [hx4]; calc (x 0 + x 1 + x 2 + x 3) + x 3 = (x 3 + x 3) + (x 0 + x 1 + x 2) := by abel
          _ = x 0 + x 1 + x 2 := by rw [hadd2, zero_add]
      rw [this, ← hy_eq]; exact hy
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, by rw [hx4, ← hy_eq]⟩
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hmem i

/-- Part 2, §I.2: When `l = 4` (`3 x₅ = ∑_{j=1}^4 k_j x_j` with `k_j ∈ {±1}`), the no-triangle
condition forces `3 ‖x₅‖² < 2 ‖x₅‖²`, a contradiction. -/
theorem part2_index_three_l4_contradiction (x5 : E4) (x : Fin 4 → E4) (k : Fin 4 → ℝ)
    (hx5_ne : x5 ≠ 0)
    (hk : ∀ j, k j = 1 ∨ k j = -1)
    (hx_lt : ∀ j, ‖x j‖ ^ 2 < 1)
    (hrel : (3 : ℝ) • x5 = ∑ j : Fin 4, k j • x j)
    (hno_tri : ∀ j, 1 ≤ ‖x5 - k j • x j‖ ^ 2) :
    False := by
  have hinner : ∀ j, 2 * inner ℝ x5 (k j • x j) < ‖x5‖ ^ 2 := by
    intro j
    have hkj_sq : (k j) ^ 2 = 1 := by rcases hk j with h | h <;> simp [h]
    have hexp : ‖x5 - k j • x j‖ ^ 2 =
        ‖x5‖ ^ 2 - 2 * inner ℝ x5 (k j • x j) + ‖k j • x j‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hkx_sq : ‖k j • x j‖ ^ 2 = ‖x j‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hkj_sq, one_mul]
    linarith [hno_tri j, hx_lt j]
  have hsum_lt : ∑ j : Fin 4, 2 * inner ℝ x5 (k j • x j) < 4 * ‖x5‖ ^ 2 := by
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
      fun j _ => hinner j
    simpa using h
  have hsum_eq : ∑ j : Fin 4, 2 * inner ℝ x5 (k j • x j) = 6 * ‖x5‖ ^ 2 := by
    rw [← Finset.mul_sum, ← inner_sum, ← hrel, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hpos : 0 < ‖x5‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx5_ne)
  linarith

/-! ## Section II.1: Sharp five-phase cosine lower bound and density bound `d ≤ 1/√20` -/

/-- Key tangent-line majorization: for EVERY `r ∈ [0, π]`,
`cos r ≤ cos(π/5) - sin(π/5) * (r - π/5)`. -/
lemma cos_le_tangent_at_pi_div_five {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    Real.cos r ≤ Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * (r - Real.pi / 5) := by
  let g : ℝ → ℝ := fun t =>
    Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * (t - Real.pi / 5) - Real.cos t
  suffices h : 0 ≤ g r by simp only [g] at h; linarith
  have hderiv : ∀ t, HasDerivAt g (Real.sin t - Real.sin (Real.pi / 5)) t := by
    intro t
    have h1 : HasDerivAt (fun x => Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * (x - Real.pi / 5))
        (-Real.sin (Real.pi / 5)) t := by
      have ha : HasDerivAt (fun x => x - Real.pi / 5) 1 t := (hasDerivAt_id t).sub_const _
      have hb := ha.const_mul (Real.sin (Real.pi / 5))
      have hc := hb.const_sub (Real.cos (Real.pi / 5))
      simpa using hc
    have h2 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    convert h1.sub h2 using 1; ring
  have hg_pi5 : g (Real.pi / 5) = 0 := by simp [g]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases h1 : r ≤ Real.pi / 5
  · have hanti : AntitoneOn g (Set.Icc 0 (Real.pi / 5)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        have hsin : Real.sin t ≤ Real.sin (Real.pi / 5) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith [ht.2]) ht.2.le
        linarith
    have := hanti ⟨hr0, h1⟩ ⟨by positivity, le_rfl⟩ h1
    linarith
  · push Not at h1
    by_cases h2 : r ≤ 4 * Real.pi / 5
    · have hmono : MonotoneOn g (Set.Icc (Real.pi / 5) (4 * Real.pi / 5)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t).deriv]
          have hsin : Real.sin (Real.pi / 5) ≤ Real.sin t := by
            by_cases hmid : t ≤ Real.pi / 2
            · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid ht.1.le
            · push Not at hmid
              rw [← Real.sin_pi_sub t]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
          linarith
      have := hmono ⟨le_rfl, by linarith⟩ ⟨h1.le, h2⟩ h1.le
      linarith
    · push Not at h2
      have hanti : AntitoneOn g (Set.Icc (4 * Real.pi / 5) Real.pi) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hderiv t).deriv]
          rw [← Real.sin_pi_sub t]
          have hsin : Real.sin (Real.pi - t) ≤ Real.sin (Real.pi / 5) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2]) (by linarith) (by linarith [ht.1])
          linarith
      have hge_pi : g Real.pi ≤ g r := hanti ⟨h2.le, hrpi⟩ ⟨by linarith, le_rfl⟩ hrpi
      have hg_pi_pos : 0 ≤ g Real.pi := by
        simp only [g, Real.cos_pi]
        have hcos_gt : (0.8 : ℝ) < Real.cos (Real.pi / 5) := by
          rw [Real.cos_pi_div_five]
          have h5 : (2.2 : ℝ) < Real.sqrt 5 := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
          linarith
        have hsin_nn : 0 ≤ Real.sin (Real.pi / 5) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
        have hsin_lt : Real.sin (Real.pi / 5) < 0.6 := by
          have hsq : Real.sin (Real.pi / 5) ^ 2 + Real.cos (Real.pi / 5) ^ 2 = 1 :=
            Real.sin_sq_add_cos_sq _
          nlinarith
        have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
        nlinarith
      linarith

/-- Part 2, §II.1: For any five angles `t : Fin 5 → ℝ` with `|t i| ≤ π` and `∑ |t i| ≥ π`,
we have `∑ cos (t i) ≤ 5 cos(π / 5)`, equivalently `∑ (-cos (t i)) ≥ -5 cos(π / 5)`. -/
theorem part2_five_phase_cosine_bound (t : Fin 5 → ℝ)
    (ht : ∀ i, |t i| ≤ Real.pi)
    (hsum : Real.pi ≤ ∑ i : Fin 5, |t i|) :
    ∑ i : Fin 5, Real.cos (t i) ≤ 5 * Real.cos (Real.pi / 5) := by
  have hstep : ∀ i : Fin 5,
      Real.cos (t i) ≤ Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * (|t i| - Real.pi / 5) := by
    intro i
    rw [← Real.cos_abs (t i)]
    exact cos_le_tangent_at_pi_div_five (abs_nonneg _) (ht i)
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrhs : ∑ i : Fin 5, (Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * (|t i| - Real.pi / 5)) =
      5 * Real.cos (Real.pi / 5) - Real.sin (Real.pi / 5) * ((∑ i : Fin 5, |t i|) - Real.pi) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hrhs] at hsum_le
  nlinarith

/-- Part 2, §II.1: Algebraic identity `c / (2 (1 + c)) = 1 / √20` for `c = cos(π / 5) = (1 + √5)/4`,
giving the phase bound `d ≤ 1 / √20` from `-5 c (1/2 - d) ≤ -5 d`. -/
theorem part2_phase_density_bound {d : ℝ}
    (hphase : -(5 * Real.cos (Real.pi / 5)) * (1 / 2 - d) ≤ -5 * d) :
    d ≤ 1 / Real.sqrt 20 := by
  set c := Real.cos (Real.pi / 5)
  have hc_eq : c = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h20_eq : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    have : (20 : ℝ) = 2 ^ 2 * 5 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hc_pos : 0 < 1 + c := by rw [hc_eq]; linarith
  have hd_le : d ≤ c / (2 * (1 + c)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hident : c / (2 * (1 + c)) = 1 / Real.sqrt 20 := by
    rw [hc_eq, h20_eq]
    have hden : 2 * (1 + (1 + Real.sqrt 5) / 4) ≠ 0 := by linarith
    have hden2 : 2 * Real.sqrt 5 ≠ 0 := by positivity
    field_simp
    nlinarith
  linarith

/-! ## Section II.2: Cap overlap bound, polytope convexity, and final contradiction -/

lemma overlapMaj_eq_rpow {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    overlapMaj a = 2 * (1 - Real.sqrt a) ^ ((5 : ℝ) / 2) := by
  unfold overlapMaj
  have h1s : 0 ≤ 1 - Real.sqrt a := by
    have : Real.sqrt a ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    linarith
  have h52 : ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [h52, Real.rpow_add' h1s (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow]
  ring

/-- Part 2, §II.2: Normalized 4D ball-cap overlap integral bound
`(16 / (3π)) ∫_{√a}^1 (1 - t²)^(3/2) dt ≤ overlapMaj a` for `0 ≤ a ≤ 1`. -/
theorem part2_cap_overlap_le {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (16 / (3 * Real.pi)) * ∫ t in (Real.sqrt a)..1, (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) ≤
      overlapMaj a := by
  unfold overlapMaj
  set s := Real.sqrt a
  have hs0 : 0 ≤ s := Real.sqrt_nonneg a
  have hs1 : s ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
  have hpt : ∀ t ∈ Set.Icc s 1,
      (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) ≤ 2 * Real.sqrt 2 * ((1 - t) * Real.sqrt (1 - t)) := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := by linarith
    have h1t2 : 1 - t ^ 2 ≤ 2 * (1 - t) := by nlinarith
    have hsq : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 2 * Real.sqrt (1 - t) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt h1t2
    calc (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)
        ≤ (2 * (1 - t)) * (Real.sqrt 2 * Real.sqrt (1 - t)) :=
          mul_le_mul h1t2 hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Real.sqrt 2 * ((1 - t) * Real.sqrt (1 - t)) := by ring
  have hint_exact : ∫ t in s..1, (1 - t) * Real.sqrt (1 - t) =
      (2 / 5) * (1 - s) ^ 2 * Real.sqrt (1 - s) := by
    have hcomp : ∫ t in s..1, (1 - t) * Real.sqrt (1 - t) =
        ∫ u in (0 : ℝ)..(1 - s), u * Real.sqrt u := by
      have := intervalIntegral.integral_comp_sub_left (fun u => u * Real.sqrt u) (1 : ℝ) (a := s) (b := 1)
      simpa using this
    rw [hcomp]
    have hpow : Set.EqOn (fun u => u * Real.sqrt u) (fun u => u ^ ((3 : ℝ) / 2)) (Set.uIcc (0 : ℝ) (1 - s)) := by
      intro u hu
      dsimp only
      have hu0 : 0 ≤ u := by rw [Set.uIcc_of_le (by linarith)] at hu; exact hu.1
      have h1 : u * Real.sqrt u = u ^ (1 : ℝ) * u ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h1, ← Real.rpow_add' hu0 (by norm_num)]
      norm_num
    rw [intervalIntegral.integral_congr hpow, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have h52 : (1 - s) ^ ((3 : ℝ) / 2 + 1) = (1 - s) ^ 2 * Real.sqrt (1 - s) := by
      have h1s : 0 ≤ 1 - s := by linarith
      have : ((3 : ℝ) / 2 + 1) = (2 : ℝ) + (1 : ℝ) / 2 := by norm_num
      rw [this, Real.rpow_add' h1s (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [h52]; ring
  have hcont1 : Continuous (fun t : ℝ => (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ => 2 * Real.sqrt 2 * ((1 - t) * Real.sqrt (1 - t))) := by fun_prop
  have hint_le : ∫ t in s..1, (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) ≤
      2 * Real.sqrt 2 * ((2 / 5) * (1 - s) ^ 2 * Real.sqrt (1 - s)) := by
    calc ∫ t in s..1, (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)
        ≤ ∫ t in s..1, 2 * Real.sqrt 2 * ((1 - t) * Real.sqrt (1 - t)) :=
          intervalIntegral.integral_mono_on hs1 (hcont1.intervalIntegrable _ _)
            (hcont2.intervalIntegrable _ _) hpt
      _ = 2 * Real.sqrt 2 * ∫ t in s..1, (1 - t) * Real.sqrt (1 - t) :=
          intervalIntegral.integral_const_mul _ _
      _ = 2 * Real.sqrt 2 * ((2 / 5) * (1 - s) ^ 2 * Real.sqrt (1 - s)) := by rw [hint_exact]
  have hconst : (16 / (3 * Real.pi)) * (2 * Real.sqrt 2 * (2 / 5)) ≤ 2 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h2 : Real.sqrt 2 < 1.42 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc (16 / (3 * Real.pi)) * ∫ t in s..1, (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)
      ≤ (16 / (3 * Real.pi)) * (2 * Real.sqrt 2 * ((2 / 5) * (1 - s) ^ 2 * Real.sqrt (1 - s))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((16 / (3 * Real.pi)) * (2 * Real.sqrt 2 * (2 / 5))) * ((1 - s) ^ 2 * Real.sqrt (1 - s)) := by ring
    _ ≤ 2 * ((1 - s) ^ 2 * Real.sqrt (1 - s)) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 2 * (1 - s) ^ 2 * Real.sqrt (1 - s) := by ring

/-- Convexity of `overlapMaj` on `[0, 1]` by composition of the convex antitone function
`s ↦ 2 (1 - s)^(5/2)` with the concave function `√·`. -/
theorem overlapMaj_convexOn : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) overlapMaj := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy_mem ⊢
  rw [overlapMaj_eq_rpow hx.1 hx.2, overlapMaj_eq_rpow hy.1 hy.2,
      overlapMaj_eq_rpow hxy_mem.1 hxy_mem.2]
  -- Concavity of √·: a √x + b √y ≤ √(a x + b y).
  have hsqrt_conc : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    have hsq := concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h := hsq.2 hx.1 hy.1 ha hb hab
    simpa [smul_eq_mul, Real.sqrt_eq_rpow] using h
  -- Antitonicity of y ↦ y^(5/2) on [0, ∞) composed with 1 - ·:
  have h1x : 0 ≤ 1 - Real.sqrt x := by
    have : Real.sqrt x ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx.2
    linarith
  have h1y : 0 ≤ 1 - Real.sqrt y := by
    have : Real.sqrt y ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy.2
    linarith
  have h1xy : 0 ≤ 1 - Real.sqrt (a * x + b * y) := by
    have : Real.sqrt (a * x + b * y) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hxy_mem.2
    linarith
  have hstep1 : (1 - Real.sqrt (a * x + b * y)) ^ ((5 : ℝ) / 2) ≤
      (a * (1 - Real.sqrt x) + b * (1 - Real.sqrt y)) ^ ((5 : ℝ) / 2) := by
    apply Real.rpow_le_rpow h1xy _ (by norm_num)
    have : a * (1 - Real.sqrt x) + b * (1 - Real.sqrt y) =
        1 - (a * Real.sqrt x + b * Real.sqrt y) := by nlinarith
    linarith
  -- Convexity of t ↦ t^(5/2) on [0, ∞):
  have hstep2 : (a * (1 - Real.sqrt x) + b * (1 - Real.sqrt y)) ^ ((5 : ℝ) / 2) ≤
      a * (1 - Real.sqrt x) ^ ((5 : ℝ) / 2) + b * (1 - Real.sqrt y) ^ ((5 : ℝ) / 2) := by
    have hc := convexOn_rpow (by norm_num : (1 : ℝ) ≤ 5 / 2)
    simpa [smul_eq_mul] using hc.2 h1x h1y ha hb hab
  linarith

/-- Helper: strict upper bound on `overlapMaj a` via squaring. -/
private lemma overlapMaj_lt_of_bounds {a s0 c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s0)
    (hs : s0 ^ 2 < a) (hc : 0 ≤ c) (_h1s : 0 ≤ 1 - s0)
    (hbound : 4 * (1 - s0) ^ 5 < c ^ 2) :
    overlapMaj a < c := by
  unfold overlapMaj
  have hsqrt_gt : s0 < Real.sqrt a := by
    nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]
  have h1sa_lt : 1 - Real.sqrt a < 1 - s0 := by linarith
  have h1sa_nn : 0 ≤ 1 - Real.sqrt a := by
    have : Real.sqrt a ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    linarith
  have hsq_lhs : (2 * (1 - Real.sqrt a) ^ 2 * Real.sqrt (1 - Real.sqrt a)) ^ 2 =
      4 * (1 - Real.sqrt a) ^ 5 := by
    have h := Real.sq_sqrt h1sa_nn
    calc (2 * (1 - Real.sqrt a) ^ 2 * Real.sqrt (1 - Real.sqrt a)) ^ 2
        = 4 * (1 - Real.sqrt a) ^ 4 * (Real.sqrt (1 - Real.sqrt a)) ^ 2 := by ring
      _ = 4 * (1 - Real.sqrt a) ^ 4 * (1 - Real.sqrt a) := by rw [h]
      _ = 4 * (1 - Real.sqrt a) ^ 5 := by ring
  have hpow_lt : (1 - Real.sqrt a) ^ 5 < (1 - s0) ^ 5 :=
    pow_lt_pow_left₀ h1sa_lt h1sa_nn (by norm_num)
  have hnn : 0 ≤ 2 * (1 - Real.sqrt a) ^ 2 * Real.sqrt (1 - Real.sqrt a) := by positivity
  nlinarith

/-- The six vertex bounds from Part 2, §II.2 table. -/
lemma part2_vertex_bounds :
    overlapMaj (4 / 5) < 0.008 ∧
    overlapMaj (2 / 5) < 0.17 ∧
    overlapMaj (8 / 15) < 0.08 ∧
    overlapMaj (3 / 5) < 0.05 ∧
    overlapMaj (16 / 25) < 0.036 ∧
    overlapMaj (2 / 3) < 0.03 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.8944)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.6324)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.7302)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.7745)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.7999)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact overlapMaj_lt_of_bounds (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 0.8164)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Part 2, §II.2 (Polytope bound): For any `a : Fin 5 → ℝ` ordered increasingly
(`0 ≤ a 0 ≤ a 1 ≤ a 2 ≤ a 3 ≤ a 4 ≤ 4/5`) with `(∑ i, a i) + a 0 ≥ 4`,
the sum of overlap majorants satisfies `∑ i, overlapMaj (a i) < 1 / 4`. -/
theorem part2_polytope_overlap_sum_lt_quarter (a : Fin 5 → ℝ)
    (_ha0 : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 4 / 5)
    (hmono : a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 ∧ a 3 ≤ a 4)
    (hsum : 4 ≤ (∑ i : Fin 5, a i) + a 0) :
    ∑ i : Fin 5, overlapMaj (a i) < 1 / 4 := by
  -- Set u_i = 4/5 - a_i (decreasing nonnegative), with u_0 + ∑ u_i ≤ 4/5.
  -- Decompose u as a convex combination of 0 and the 5 vertices v_1..v_5 using nonnegative
  -- weights w_k = ((k+1)/(4/5)) * (u_{k-1} - u_k) for k = 1..5 (with u_5 = 0), and w_0 = 1 - ∑ w_k!
  let u : Fin 5 → ℝ := fun i => 4 / 5 - a i
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by simp [u]; linarith [ha_le i]
  have hu_anti : u 4 ≤ u 3 ∧ u 3 ≤ u 2 ∧ u 2 ≤ u 1 ∧ u 1 ≤ u 0 := by
    simp [u]; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hu_sum : u 0 + (u 0 + u 1 + u 2 + u 3 + u 4) ≤ 4 / 5 := by
    rw [Fin.sum_univ_five] at hsum
    simp only [u]; linarith
  -- Six convex weights w0, w1, w2, w3, w4, w5 ≥ 0 summing to 1:
  let w1 : ℝ := (2 / (4 / 5)) * (u 0 - u 1)
  let w2 : ℝ := (3 / (4 / 5)) * (u 1 - u 2)
  let w3 : ℝ := (4 / (4 / 5)) * (u 2 - u 3)
  let w4 : ℝ := (5 / (4 / 5)) * (u 3 - u 4)
  let w5 : ℝ := (6 / (4 / 5)) * u 4
  let w0 : ℝ := 1 - (w1 + w2 + w3 + w4 + w5)
  have hw1 : 0 ≤ w1 := by dsimp [w1]; nlinarith [hu_anti.2.2.2]
  have hw2 : 0 ≤ w2 := by dsimp [w2]; nlinarith [hu_anti.2.2.1]
  have hw3 : 0 ≤ w3 := by dsimp [w3]; nlinarith [hu_anti.2.1]
  have hw4 : 0 ≤ w4 := by dsimp [w4]; nlinarith [hu_anti.1]
  have hw5 : 0 ≤ w5 := by dsimp [w5]; nlinarith [hu_nn 4]
  have hwsum_le : w1 + w2 + w3 + w4 + w5 ≤ 1 := by
    have : w1 + w2 + w3 + w4 + w5 = (5 / 4) * (2 * u 0 + u 1 + u 2 + u 3 + u 4) := by
      dsimp [w1, w2, w3, w4, w5]; ring
    linarith
  have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith
  -- Vertices in a-coordinates:
  -- v0 = (4/5, 4/5, 4/5, 4/5, 4/5)
  -- v1 = (2/5, 4/5, 4/5, 4/5, 4/5)
  -- v2 = (8/15, 8/15, 4/5, 4/5, 4/5)
  -- v3 = (3/5, 3/5, 3/5, 4/5, 4/5)
  -- v4 = (16/25, 16/25, 16/25, 16/25, 4/5)
  -- v5 = (2/3, 2/3, 2/3, 2/3, 2/3)
  let V : Fin 6 → Fin 5 → ℝ := fun k =>
    match k.val with
    | 0 => ![4/5, 4/5, 4/5, 4/5, 4/5]
    | 1 => ![2/5, 4/5, 4/5, 4/5, 4/5]
    | 2 => ![8/15, 8/15, 4/5, 4/5, 4/5]
    | 3 => ![3/5, 3/5, 3/5, 4/5, 4/5]
    | 4 => ![16/25, 16/25, 16/25, 16/25, 4/5]
    | _ => ![2/3, 2/3, 2/3, 2/3, 2/3]
  let W : Fin 6 → ℝ := ![w0, w1, w2, w3, w4, w5]
  have hW_nn : ∀ k : Fin 6, 0 ≤ W k := by
    intro k; fin_cases k <;> simp [W, hw0, hw1, hw2, hw3, hw4, hw5]
  have hW_sum : ∑ k : Fin 6, W k = 1 := by
    rw [Fin.sum_univ_six]; simp [W, w0]; ring
  have ha_repr : ∀ i : Fin 5, a i = ∑ k : Fin 6, W k * V k i := by
    intro i
    rw [Fin.sum_univ_six]
    fin_cases i <;> simp [W, V, w0, w1, w2, w3, w4, w5, u] <;> ring
  have hV_mem : ∀ k : Fin 6, ∀ i : Fin 5, V k i ∈ Set.Icc (0 : ℝ) 1 := by
    intro k i; fin_cases k <;> fin_cases i <;> simp [V] <;> norm_num
  have hcoord_le : ∀ i : Fin 5, overlapMaj (a i) ≤ ∑ k : Fin 6, W k * overlapMaj (V k i) := by
    intro i
    rw [ha_repr i]
    have h := overlapMaj_convexOn.map_sum_le (t := Finset.univ) (w := W) (p := fun k => V k i)
      (fun k _ => hW_nn k) hW_sum (fun k _ => hV_mem k i)
    simpa [smul_eq_mul] using h
  have hsum_le : ∑ i : Fin 5, overlapMaj (a i) ≤
      ∑ k : Fin 6, W k * (∑ i : Fin 5, overlapMaj (V k i)) := by
    calc ∑ i : Fin 5, overlapMaj (a i)
        ≤ ∑ i : Fin 5, ∑ k : Fin 6, W k * overlapMaj (V k i) :=
          Finset.sum_le_sum fun i _ => hcoord_le i
      _ = ∑ k : Fin 6, ∑ i : Fin 5, W k * overlapMaj (V k i) := Finset.sum_comm
      _ = ∑ k : Fin 6, W k * (∑ i : Fin 5, overlapMaj (V k i)) :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := part2_vertex_bounds
  have hV_lt : ∀ k : Fin 6, ∑ i : Fin 5, overlapMaj (V k i) < 1 / 4 := by
    intro k
    rw [Fin.sum_univ_five]
    fin_cases k <;> simp [V] <;> linarith
  -- Since W k ≥ 0 and ∑ W k = 1 and each vertex sum < 1/4, convex combination < 1/4!
  have hstrict : ∑ k : Fin 6, W k * (∑ i : Fin 5, overlapMaj (V k i)) < 1 / 4 := by
    have hlt_max : ∀ k : Fin 6, ∑ i : Fin 5, overlapMaj (V k i) ≤ 0.21 := by
      intro k; rw [Fin.sum_univ_five]; fin_cases k <;> simp [V] <;> linarith
    calc ∑ k : Fin 6, W k * (∑ i : Fin 5, overlapMaj (V k i))
        ≤ ∑ k : Fin 6, W k * 0.21 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlt_max k) (hW_nn k)
      _ = (∑ k : Fin 6, W k) * 0.21 := (Finset.sum_mul _ _ _).symm
      _ = 0.21 := by rw [hW_sum, one_mul]
      _ < 1 / 4 := by norm_num
  linarith

/-- Part 2, §II.2 (Final numerical contradiction): `3 π² / 128 > 1 / √20`, ruling out
every lattice covolume in `(4, 6)`. -/
theorem part2_final_numerical_contradiction :
    1 / Real.sqrt 20 < 3 * Real.pi ^ 2 / 128 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h20 : (4.47 : ℝ) < Real.sqrt 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20), Real.sqrt_nonneg 20]
  have hpos : (0 : ℝ) < Real.sqrt 20 := by positivity
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Part 2, §II.2: Combining the phase bound `d ≤ 1 / √20` and the inclusion-exclusion
five-overlap bound `d ≥ (π²/32) (1 - ∑ overlapMaj (a i))` gives a contradiction. -/
theorem part2_five_overlap_contradiction {d : ℝ} (a : Fin 5 → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 4 / 5)
    (hmono : a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ a 2 ≤ a 3 ∧ a 3 ≤ a 4)
    (hsum : 4 ≤ (∑ i : Fin 5, a i) + a 0)
    (hphase : d ≤ 1 / Real.sqrt 20)
    (hie : (Real.pi ^ 2 / 32) * (1 - ∑ i : Fin 5, overlapMaj (a i)) ≤ d) :
    False := by
  have hlt := part2_polytope_overlap_sum_lt_quarter a ha0 ha_le hmono hsum
  have hpi_sq : (0 : ℝ) < Real.pi ^ 2 / 32 := by positivity
  have hd_gt : 3 * Real.pi ^ 2 / 128 < d := by nlinarith
  linarith [part2_final_numerical_contradiction]

/-- Part 2, Theorem 1 (Covolume consequence): a sublattice of `D₄` of integer index `m ≥ 1`
has covolume `2m`; if `2m < 6`, then `2m = 2` or `2m = 4`. -/
theorem part2_covolume_two_or_four {m : ℕ} (hm : 1 ≤ m) (h6 : 2 * m < 6) :
    2 * m = 2 ∨ 2 * m = 4 := by
  omega

end D4Rigidity
