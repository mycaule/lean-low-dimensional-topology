/-
Adapted from xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0), selected declarations
of TakhtajanTeo/Ch1/S1_5_Variational.lean, S6_HyperbolicMetricVariation.lean,
WRegFoundation.lean and Eq124General.lean. Complete selected proofs retain
the original mathematical namespace and the existing LiZhongQC constants.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.QCVariationPlane
public import LowDimensionalTopology.External.LiZhongQC.Ch10.S33_BersEmbedding
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Actual normalized half-plane variations and harmonic coefficients -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Complex Set MeasureTheory Metric Filter Topology
open scoped ENNReal ComplexConjugate Classical Real

namespace TakhtajanTeo
open LiZhongQC

/-- The reflection extension of a Beltrami differential on `𝕌` to the plane: `μ` on `𝕌`, `\overline{μ(z̄)}` on the
lower half-plane, `0` on `ℝ`. -/
def extU (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then μ z else if z.im < 0 then conj (μ (conj z)) else 0

/-- `w_μ` in the model `𝕌` (TT:1206): the q.c. map of `ℂ` with Beltrami differential `extU μ`, fixing `0, 1, ∞`. -/
def wU (μ : ℂ → ℂ) : ℂ → ℂ := normalizedSolution (extU μ)

/-- The kernel `R(z, u) = z(z - 1)/((u - z) u (u - 1))` for the model `𝕌` (TT:1209). -/
def kernelRU (z u : ℂ) : ℂ := z * (z - 1) / ((u - z) * u * (u - 1))

/-- (TT:1209) `R(z, u) = 1/(u - z) + (z - 1)/u - z/(u - 1)`. -/
theorem kernelRU_partial_fractions {z u : ℂ} (h1 : u ≠ z) (h2 : u ≠ 0) (h3 : u ≠ 1) :
    kernelRU z u = 1 / (u - z) + (z - 1) / u - z / (u - 1) := by
  unfold kernelRU
  field_simp [sub_ne_zero.mpr h1, h2, sub_ne_zero.mpr h3]
  ring

/-- **(1.21)** (TT:1199–1203). For `μ ∈ L∞(𝕌)` with `‖μ‖∞ ≤ k` and `ε` with `|ε| k < 1`:
`∂/∂ε w_{εμ}(z) = -(1/π) ∬_𝕌 R(w_{εμ}(z), w_{εμ}(u)) μ(u) (w_{εμ})_u(u)² d²u`,
`∂/∂ε̄ w_{εμ}(z) = -(1/π) ∬_𝕌 R(w_{εμ}(z), \overline{w_{εμ}(u)}) \overline{μ(u) (w_{εμ})_u(u)²} d²u`. -/
theorem eq_1_21 {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hμ : IsBeltramiCoeff μ upperHalf k) {ε : ℂ} (hε : ‖ε‖ * k < 1)
    (z : ℂ) :
    dz (fun e => wU (fun u => e * μ u) z) ε =
        -(1 / π) * ∫ u in upperHalf, kernelRU (wU (fun v => ε * μ v) z) (wU (fun v => ε * μ v) u) * μ u *
          dz (wU fun v => ε * μ v) u ^ 2 ∧
      dzbar (fun e => wU (fun u => e * μ u) z) ε =
        -(1 / π) * ∫ u in upperHalf, kernelRU (wU (fun v => ε * μ v) z) (conj (wU (fun v => ε * μ v) u)) *
          conj (μ u * dz (wU fun v => ε * μ v) u ^ 2) :=
  QCV.qcv_plane_reflection_dz hk hμ hε z

/-- `F[μ] = ∂/∂ε|_{ε=0} w_{εμ}` (TT:1215). -/
def varF (μ : ℂ → ℂ) (z : ℂ) : ℂ := dz (fun e => wU (fun u => e * μ u) z) 0

/-- `Φ[μ] = ∂/∂ε̄|_{ε=0} w_{εμ}` (TT:1215). -/
def varPhi (μ : ℂ → ℂ) (z : ℂ) : ℂ := dzbar (fun e => wU (fun u => e * μ u) z) 0

/-- (1.22) for every bound `k ≥ 0` (the hypothesis `k < 1` of `eq_1_22` is not used: the formula is at `ε = 0`). -/
theorem eq_1_22_of_bounded {μ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hμ : IsBeltramiCoeff μ upperHalf k) (z : ℂ) :
    varF μ z = -(1 / π) * ∫ u in upperHalf, kernelRU z u * μ u ∧
      varPhi μ z = -(1 / π) * ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u) := by
  have hext : extU (fun v => (0 : ℂ) * μ v) = 0 := by
    funext u
    simp only [extU, zero_mul, map_zero, ite_self, Pi.zero_apply]
  have hw0 : wU (fun v => (0 : ℂ) * μ v) = id := by
    unfold wU
    rw [hext]
    exact bB_l_normalizedSolution_zero
  have hdz : ∀ u, dz (id : ℂ → ℂ) u = 1 := by
    intro u
    simp [dz]
  obtain ⟨h1, h2⟩ := eq_1_21 (ε := 0) hk0 hμ (by simp) z
  rw [hw0] at h1 h2
  refine ⟨?_, ?_⟩
  · unfold varF
    rw [h1]
    simp only [id_eq, hdz, one_pow, mul_one]
  · unfold varPhi
    rw [h2]
    simp only [id_eq, hdz, one_pow, mul_one]

/-- **(1.22)** (TT:1221–1226). `F[μ](z) = -(1/π) ∬_𝕌 R(z, u) μ(u) d²u` and
`Φ[μ](z) = -(1/π) ∬_𝕌 R(z, ū) \overline{μ(u)} d²u`. -/
theorem eq_1_22 {μ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (_hk : k < 1) (hμ : IsBeltramiCoeff μ upperHalf k) (z : ℂ) :
    varF μ z = -(1 / π) * ∫ u in upperHalf, kernelRU z u * μ u ∧
      varPhi μ z = -(1 / π) * ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u) := by
  exact eq_1_22_of_bounded hk0 hμ z

/-! ### Holomorphy of the kernel integral `z ↦ ∫_𝕌 R(z, ū) \overline{μ(u)}` (helpers for `varPhi_holomorphic`) -/

theorem measurableSet_upperHalf_aux : MeasurableSet upperHalf :=
  measurableSet_lt measurable_const Complex.measurable_im

/-- The function `‖u‖⁻¹` is locally integrable at `0` in the plane. -/
theorem phiKernel_inv_norm_integrableOn : IntegrableOn (fun u : ℂ => ‖u‖⁻¹) (ball 0 (1 / 2)) := by
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by simp
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp) (by rw [hfin]; norm_num) ?_ ?_
  · refine (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x _ => ?_)
    rw [Real.rpow_neg_one, norm_inv, norm_norm, one_mul]
  · exact (measurable_norm.inv).aestronglyMeasurable

/-- Integrable majorant `‖u‖⁻¹ ‖u - 1‖⁻¹ (1 + ‖u‖)⁻¹` for the kernel `R(z, ū)`. -/
theorem phiKernel_majorant_integrable :
    Integrable (fun u : ℂ => ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹) := by
  have hmeas : Measurable (fun u : ℂ => ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹) := by fun_prop
  have hA : Integrable (fun u : ℂ => (ball (0 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u‖⁻¹) u) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact phiKernel_inv_norm_integrableOn.const_mul 2
  have hB : Integrable (fun u : ℂ => (ball (1 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u - 1‖⁻¹) u) := by
    have := hA.comp_sub_right (1 : ℂ)
    refine this.congr (ae_of_all _ fun u => ?_)
    simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
  have hC : Integrable (fun u : ℂ => 24 * (1 + ‖u‖) ^ (-(3 : ℝ))) := by
    have hfin : (Module.finrank ℝ ℂ : ℝ) < 3 := by simp; norm_num
    exact (integrable_one_add_norm (μ := volume) hfin).const_mul 24
  refine ((hA.add hB).add hC).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have hω : 0 ≤ ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hω]
  by_cases h0 : u ∈ ball (0 : ℂ) (1 / 2)
  · have hs : 1 / 2 ≤ ‖u - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) u
      rw [← norm_neg (u - 1), neg_sub] at *
      have h1 : ‖u‖ < 1 / 2 := by simpa using h0
      simp at this; linarith
    have h1 : ‖u - 1‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : (1 + ‖u‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg u])
    have hB0 : 0 ≤ (ball (1 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u - 1‖⁻¹) u := by
      exact indicator_nonneg (fun _ _ => by positivity) _
    have hC0 : 0 ≤ 24 * (1 + ‖u‖) ^ (-(3 : ℝ)) := by positivity
    simp only [Pi.add_apply, indicator_of_mem h0]
    have : ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹ ≤ ‖u‖⁻¹ * 2 * 1 := by
      gcongr
    linarith
  · by_cases h1 : u ∈ ball (1 : ℂ) (1 / 2)
    · have hs : 1 / 2 ≤ ‖u‖ := by
        have h1' : ‖u - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using h1
        have := norm_sub_norm_le (1 : ℂ) (1 - u)
        have h3 := norm_sub_norm_le (1 : ℂ) (1 - u)
        have h4 : ‖1 - u‖ = ‖u - 1‖ := norm_sub_rev 1 u
        have h5 : ‖(1 : ℂ) - (1 - u)‖ = ‖u‖ := by simp
        linarith [norm_nonneg (u - 1), norm_sub_norm_le (1 : ℂ) (1 - u), norm_one (α := ℂ)]
      have h2 : ‖u‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h3 : (1 + ‖u‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg u])
      have hA0 : 0 ≤ (ball (0 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u‖⁻¹) u := by
        exact indicator_nonneg (fun _ _ => by positivity) _
      have hC0 : 0 ≤ 24 * (1 + ‖u‖) ^ (-(3 : ℝ)) := by positivity
      simp only [Pi.add_apply, indicator_of_mem h1]
      have : ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹ ≤ 2 * ‖u - 1‖⁻¹ * 1 := by
        gcongr
      linarith
    · have ht : 1 / 2 ≤ ‖u‖ := by simpa [dist_eq_norm] using h0
      have hs : 1 / 2 ≤ ‖u - 1‖ := by simpa [dist_eq_norm] using h1
      have hsu : ‖u‖ - 1 ≤ ‖u - 1‖ := by
        have := norm_sub_norm_le u 1
        simpa using this
      have hA0 : 0 ≤ (ball (0 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u‖⁻¹) u := by
        exact indicator_nonneg (fun _ _ => by positivity) _
      have hB0 : 0 ≤ (ball (1 : ℂ) (1 / 2)).indicator (fun u : ℂ => 2 * ‖u - 1‖⁻¹) u := by
        exact indicator_nonneg (fun _ _ => by positivity) _
      have key : (1 + ‖u‖) ^ 3 ≤ 24 * (‖u‖ * ‖u - 1‖ * (1 + ‖u‖)) := by
        have h8 : (1 + ‖u‖) ≤ 8 * ‖u - 1‖ := by
          by_cases h3 : ‖u‖ ≤ 3
          · linarith
          · linarith
        have h3 : (1 + ‖u‖) ≤ 3 * ‖u‖ := by linarith
        have hp : 0 ≤ 1 + ‖u‖ := by positivity
        calc (1 + ‖u‖) ^ 3 = (1 + ‖u‖) * (1 + ‖u‖) * (1 + ‖u‖) := by ring
          _ ≤ (3 * ‖u‖) * (8 * ‖u - 1‖) * (1 + ‖u‖) := by gcongr
          _ = _ := by ring
      have hX : 0 < ‖u‖ * ‖u - 1‖ * (1 + ‖u‖) := by
        have : 0 < ‖u‖ := by linarith
        have : 0 < ‖u - 1‖ := by linarith
        positivity
      have hY : 0 < (1 + ‖u‖) ^ 3 := by positivity
      have : ‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹ ≤ 24 * (1 + ‖u‖) ^ (-(3 : ℝ)) := by
        rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
          ← mul_inv, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hX hY]
        linarith
      simp only [Pi.add_apply]
      linarith

/-- Uniform lower bound `‖ū - z‖ ≥ c (1 + ‖u‖)` for `u` in the upper half-plane and `z` near `z₀ ∈ 𝕌`. -/
theorem phiKernel_lower_bound {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalf) :
    ∃ δ > 0, ∃ c, 0 < c ∧ c ≤ 1 ∧ δ ≤ z₀.im / 2 ∧
      ∀ z ∈ ball z₀ δ, ∀ u ∈ upperHalf, c * (1 + ‖u‖) ≤ ‖conj u - z‖ := by
  have hy : 0 < z₀.im := hz₀
  set δ : ℝ := z₀.im / 2 with hδ
  set R : ℝ := ‖z₀‖ + δ with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨δ, by positivity, min (1 / 4) (z₀.im / (2 * (2 * R + 3))), by positivity, (min_le_left _ _).trans (by norm_num), le_rfl, ?_⟩
  intro z hz u hu
  have hu' : 0 < u.im := hu
  have hzz : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
  have hzim : z₀.im / 2 < z.im := by
    have := abs_im_le_norm (z - z₀)
    have h2 : |z.im - z₀.im| < δ := by simpa using lt_of_le_of_lt this hzz
    have := (abs_lt.mp h2).1
    linarith
  have hznorm : ‖z‖ ≤ R := by
    have := norm_le_insert' z z₀
    linarith
  have hb1 : z₀.im / 2 ≤ ‖conj u - z‖ := by
    have := abs_im_le_norm (conj u - z)
    have h3 : (conj u - z).im = -u.im - z.im := by simp
    rw [h3] at this
    have : u.im + z.im ≤ |(-u.im - z.im)| := by
      rw [show -u.im - z.im = -(u.im + z.im) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hb2 : ‖u‖ - R ≤ ‖conj u - z‖ := by
    have h4 := norm_sub_norm_le (conj u) z
    have h5 : ‖conj u‖ = ‖u‖ := by simp
    linarith
  have hc1 : min (1 / 4) (z₀.im / (2 * (2 * R + 3))) ≤ 1 / 4 := min_le_left _ _
  have hc2 : min (1 / 4) (z₀.im / (2 * (2 * R + 3))) ≤ z₀.im / (2 * (2 * R + 3)) := min_le_right _ _
  set c := min (1 / 4) (z₀.im / (2 * (2 * R + 3))) with hc
  have hc0 : 0 < c := by positivity
  by_cases hbig : 2 * R + 2 ≤ ‖u‖
  · have : (1 + ‖u‖) / 4 ≤ ‖u‖ - R := by linarith
    nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right hc1 (by positivity : (0:ℝ) ≤ 1 + ‖u‖)]
  · replace hbig := not_le.mp hbig
    have hpos : 0 < 2 * (2 * R + 3) := by positivity
    have : c * (2 * (2 * R + 3)) ≤ z₀.im := by
      have := mul_le_mul_of_nonneg_right hc2 hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have : c * (1 + ‖u‖) ≤ c * (2 * R + 3) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hc0.le
    nlinarith

/-- Differentiation under the integral for `z ↦ ∫_𝕌 w(u) (ū - z)⁻ⁿ`, `w = m/(ū(ū-1))` (`n ≥ 1`). -/
theorem phiKernel_hasDerivAt {m : ℂ → ℂ} {k : ℝ} (hm : AEStronglyMeasurable m (volume.restrict upperHalf))
    (hb : ∀ᵐ u ∂(volume.restrict upperHalf), ‖m u‖ ≤ k) (n : ℕ) (hn : 1 ≤ n) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalf) :
    Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z₀) ^ (n + 1)) (volume.restrict upperHalf) ∧
      HasDerivAt (fun z => ∫ u in upperHalf, m u / (conj u * (conj u - 1)) / (conj u - z) ^ n)
        ((n : ℂ) * ∫ u in upperHalf, m u / (conj u * (conj u - 1)) / (conj u - z₀) ^ (n + 1)) z₀ := by
  obtain ⟨δ, hδ, c, hc0, hc1, hδy, hlow⟩ := phiKernel_lower_bound hz₀
  have hmeasF (j : ℕ) (z : ℂ) : AEStronglyMeasurable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ j)
      (volume.restrict upperHalf) := by
    refine ((hm.aemeasurable.div (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
  have hne (z : ℂ) (hz : z ∈ ball z₀ δ) (u : ℂ) (hu : u ∈ upperHalf) : conj u - z ≠ 0 := by
    intro h
    have := hlow z hz u hu
    rw [h, norm_zero] at this
    have : 0 < c * (1 + ‖u‖) := by positivity
    linarith
  set bound : ℂ → ℝ := fun u => ((n : ℝ) * |k| / c ^ (n + 1)) * (‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹) with hbound
  have hbint : Integrable bound (volume.restrict upperHalf) :=
    (phiKernel_majorant_integrable.const_mul _).integrableOn
  -- the pointwise bound for `w / (ū - z)^(j+1)` with a constant `a`
  have hpt (j : ℕ) (z : ℂ) (hz : z ∈ ball z₀ δ) (u : ℂ) (hu : u ∈ upperHalf) (hmu : ‖m u‖ ≤ k) :
      ‖m u / (conj u * (conj u - 1)) / (conj u - z) ^ (j + 1)‖ ≤
        (|k| / c ^ (j + 1)) * (‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹) := by
    have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by simp [h] at hu; exact absurd hu (by simp [upperHalf]))
    have hu1 : 0 < ‖u - 1‖ := norm_pos_iff.mpr (fun h => by
      have : u = 1 := sub_eq_zero.mp h
      subst this; exact absurd hu (by simp [upperHalf]))
    have hd := hlow z hz u hu
    have hdpos : 0 < c * (1 + ‖u‖) := by positivity
    have hn1 : ‖conj u‖ = ‖u‖ := by simp
    have hn2 : ‖conj u - 1‖ = ‖u - 1‖ := by
      rw [show conj u - 1 = conj (u - 1) by simp]; exact RCLike.norm_conj _
    rw [norm_div, norm_div, norm_mul, norm_pow, hn1, hn2]
    have hpow : c ^ (j + 1) * (1 + ‖u‖) ≤ ‖conj u - z‖ ^ (j + 1) := by
      calc c ^ (j + 1) * (1 + ‖u‖) ≤ c ^ (j + 1) * (1 + ‖u‖) ^ (j + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_self_pow₀ (by linarith [norm_nonneg u]) (by omega)
        _ = (c * (1 + ‖u‖)) ^ (j + 1) := by rw [mul_pow]
        _ ≤ ‖conj u - z‖ ^ (j + 1) := pow_le_pow_left₀ hdpos.le hd _
    have hcp : 0 < c ^ (j + 1) * (1 + ‖u‖) := by positivity
    have hkk : ‖m u‖ ≤ |k| := hmu.trans (le_abs_self k)
    calc ‖m u‖ / (‖u‖ * ‖u - 1‖) / ‖conj u - z‖ ^ (j + 1)
        ≤ |k| / (‖u‖ * ‖u - 1‖) / (c ^ (j + 1) * (1 + ‖u‖)) := by
          apply div_le_div₀ (by positivity) _ hcp hpow
          exact div_le_div_of_nonneg_right hkk (by positivity)
      _ = _ := by
          field_simp
  have hF'meas : AEStronglyMeasurable (fun u => (n : ℂ) * (m u / (conj u * (conj u - 1)) / (conj u - z₀) ^ (n + 1)))
      (volume.restrict upperHalf) := (hmeasF (n + 1) z₀).const_mul _
  have hint : Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z₀) ^ n) (volume.restrict upperHalf) := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    refine Integrable.mono' ((phiKernel_majorant_integrable.const_mul (|k| / c ^ (j + 1))).integrableOn)
      (hmeasF _ z₀) ?_
    filter_upwards [hb, ae_restrict_mem measurableSet_upperHalf_aux] with u hmu hu
    exact hpt j z₀ (mem_ball_self hδ) u hu hmu
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict upperHalf)
    (F := fun z u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ n)
    (F' := fun z u => (n : ℂ) * (m u / (conj u * (conj u - 1)) / (conj u - z) ^ (n + 1)))
    (x₀ := z₀) (bound := bound) (s := ball z₀ δ) (ball_mem_nhds z₀ hδ) (Eventually.of_forall fun z => hmeasF n z) hint hF'meas ?_ hbint ?_
  · obtain ⟨h1, h2⟩ := key
    refine ⟨?_, ?_⟩
    · have := h1.const_mul ((n : ℂ)⁻¹)
      refine this.congr (ae_of_all _ fun u => ?_)
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only
      rw [inv_mul_cancel_left₀ hn0]
    · rw [← integral_const_mul]; exact h2
  · filter_upwards [hb, ae_restrict_mem measurableSet_upperHalf_aux] with u hmu hu
    intro z hz
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [norm_mul]
    have := hpt (j + 1) z hz u hu hmu
    simp only [hbound]
    have hnn : ‖((j + 1 : ℕ) : ℂ)‖ = ((j + 1 : ℕ) : ℝ) := Complex.norm_natCast _
    rw [hnn]
    calc ((j + 1 : ℕ) : ℝ) * ‖m u / (conj u * (conj u - 1)) / (conj u - z) ^ (j + 1 + 1)‖
        ≤ ((j + 1 : ℕ) : ℝ) * ((|k| / c ^ (j + 1 + 1)) * (‖u‖⁻¹ * ‖u - 1‖⁻¹ * (1 + ‖u‖)⁻¹)) := by
          gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_upperHalf_aux] with u hu
    intro z hz
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hz0 := hne z hz u hu
    have hd : HasDerivAt (fun z : ℂ => conj u - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (conj u)
    have hp := (hd.pow (j + 1))
    have := (hasDerivAt_const z (m u / (conj u * (conj u - 1)))).div hp (pow_ne_zero _ hz0)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Holomorphy of the kernel integral `z ↦ ∫_𝕌 R(z, ū) \overline{μ(u)} d²u` on `𝕌`, and its third derivative
`6 ∫_𝕌 \overline{μ(u)}/(ū - z)⁴ d²u` (TT:1228–1233). -/
theorem phiKernel_holomorphic {μ : ℂ → ℂ} {k : ℝ} (hμ : IsBeltramiCoeff μ upperHalf k) :
    DifferentiableOn ℂ (fun z => ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u)) upperHalf ∧
      ∀ z ∈ upperHalf, iteratedDeriv 3 (fun z => ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u)) z =
        6 * ∫ u in upperHalf, conj (μ u) / (conj u - z) ^ 4 := by
  have hm : AEStronglyMeasurable (fun u => conj (μ u)) (volume.restrict upperHalf) :=
    continuous_conj.comp_aestronglyMeasurable hμ.1
  have hb : ∀ᵐ u ∂(volume.restrict upperHalf), ‖conj (μ u)‖ ≤ k :=
    hμ.2.mono fun u hu => by simpa using hu
  set m : ℂ → ℂ := fun u => conj (μ u) with hmdef
  let W : ℕ → ℂ → ℂ := fun n z => ∫ u in upperHalf, m u / (conj u * (conj u - 1)) / (conj u - z) ^ n
  have hD (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ upperHalf) : HasDerivAt (W n) ((n : ℂ) * W (n + 1) z) z :=
    (phiKernel_hasDerivAt hm hb n hn hz).2
  have hI (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ upperHalf) :
      Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ (n + 1)) (volume.restrict upperHalf) :=
    (phiKernel_hasDerivAt hm hb n hn hz).1
  have hopen : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u) with hG
  have hGW : G = fun z => z * (z - 1) * W 1 z := by
    funext z
    simp only [hG, W]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with u
    simp only [kernelRU, hmdef, pow_one, div_eq_mul_inv, mul_inv]
    ring
  let G1 : ℂ → ℂ := fun z => (2 * z - 1) * W 1 z + z * (z - 1) * W 2 z
  let G2 : ℂ → ℂ := fun z => 2 * W 1 z + 2 * (2 * z - 1) * W 2 z + 2 * (z * (z - 1)) * W 3 z
  let G3 : ℂ → ℂ := fun z => 6 * W 2 z + 6 * (2 * z - 1) * W 3 z + 6 * (z * (z - 1)) * W 4 z
  have hfd (z : ℂ) : HasDerivAt (fun z : ℂ => z * (z - 1)) (2 * z - 1) z := by
    convert (hasDerivAt_id' z).mul ((hasDerivAt_id' z).sub_const 1) using 1
    ring
  have hg1 (z : ℂ) (hz : z ∈ upperHalf) : HasDerivAt G (G1 z) z := by
    rw [hGW]
    have := (hfd z).mul (hD 1 le_rfl hz)
    refine HasDerivAt.congr_deriv this ?_
    simp [G1]
  have hg2 (z : ℂ) (hz : z ∈ upperHalf) : HasDerivAt G1 (G2 z) z := by
    have h1 : HasDerivAt (fun y : ℂ => 2 * y - 1) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul (2 : ℂ)).sub_const 1
    have a1 := h1.mul (hD 1 le_rfl hz)
    have a2 := (hfd z).mul (hD 2 (by norm_num) hz)
    have := a1.add a2
    refine HasDerivAt.congr_deriv this ?_
    simp [G2]
    ring
  have hg3 (z : ℂ) (hz : z ∈ upperHalf) : HasDerivAt G2 (G3 z) z := by
    have h1 : HasDerivAt (fun y : ℂ => 2 * y - 1) 2 z := by
      simpa using ((hasDerivAt_id' z).const_mul (2 : ℂ)).sub_const 1
    have a1 := (hD 1 le_rfl hz).const_mul (2 : ℂ)
    have a2 := (h1.const_mul (2 : ℂ)).mul (hD 2 (by norm_num) hz)
    have a3 := ((hfd z).const_mul (2 : ℂ)).mul (hD 3 (by norm_num) hz)
    have := (a1.add a2).add a3
    refine HasDerivAt.congr_deriv this ?_
    simp [G3]
    ring
  have e1 : ∀ y ∈ upperHalf, deriv G y = G1 y := fun y hy => (hg1 y hy).deriv
  have e2 : ∀ y ∈ upperHalf, deriv (deriv G) y = G2 y := by
    intro y hy
    have : deriv G =ᶠ[𝓝 y] G1 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) e1
    rw [this.deriv_eq]; exact (hg2 y hy).deriv
  have e3 : ∀ y ∈ upperHalf, deriv (deriv (deriv G)) y = G3 y := by
    intro y hy
    have : deriv (deriv G) =ᶠ[𝓝 y] G2 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) e2
    rw [this.deriv_eq]; exact (hg3 y hy).deriv
  refine ⟨fun z hz => (hg1 z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  show iteratedDeriv 3 G z = _
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, e3 z hz]
  -- combine the three integrals
  have i2 : Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ 2) (volume.restrict upperHalf) :=
    hI 1 le_rfl hz
  have i3 : Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ 3) (volume.restrict upperHalf) :=
    hI 2 (by norm_num) hz
  have i4 : Integrable (fun u => m u / (conj u * (conj u - 1)) / (conj u - z) ^ 4) (volume.restrict upperHalf) :=
    hI 3 (by norm_num) hz
  have key : ∫ u in upperHalf, (6 * (m u / (conj u * (conj u - 1)) / (conj u - z) ^ 2) +
        6 * (2 * z - 1) * (m u / (conj u * (conj u - 1)) / (conj u - z) ^ 3) +
        6 * (z * (z - 1)) * (m u / (conj u * (conj u - 1)) / (conj u - z) ^ 4)) =
      G3 z := by
    have s1 := integral_add (i2.const_mul 6) (i3.const_mul (6 * (2 * z - 1)))
    have s2 := integral_add ((i2.const_mul 6).add (i3.const_mul (6 * (2 * z - 1)))) (i4.const_mul (6 * (z * (z - 1))))
    simp only [Pi.add_apply] at s2
    rw [s2, s1]
    simp only [G3, W, integral_const_mul]
  rw [← key]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hopen.measurableSet] with u hu
  have hu' : 0 < u.im := hu
  have ha0 : conj u ≠ 0 := fun h => by
    have h0 := (map_eq_zero (starRingEnd ℂ)).mp h
    rw [h0] at hu'; simp at hu'
  have ha1 : conj u - 1 ≠ 0 := fun h => by
    have : conj u = 1 := sub_eq_zero.mp h
    have := congrArg Complex.im this; simp at this; linarith
  have haz : conj u - z ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
    have hz' : 0 < z.im := hz
    linarith
  simp only [hmdef]
  field_simp
  ring

/-- `varPhi_holomorphic` for every bound `k ≥ 0`. -/
theorem varPhi_holomorphic_of_bounded {μ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hμ : IsBeltramiCoeff μ upperHalf k) :
    DifferentiableOn ℂ (varPhi μ) upperHalf ∧
      ∀ z ∈ upperHalf, iteratedDeriv 3 (varPhi μ) z = -(6 / π) * ∫ u in upperHalf, conj (μ u) / (conj u - z) ^ 4 := by
  have hopen : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨hdiff, hder⟩ := phiKernel_holomorphic hμ
  have hvar : varPhi μ = fun z => (-(1 / π : ℝ) : ℂ) *
      ∫ u in upperHalf, kernelRU z (conj u) * conj (μ u) := by
    funext z
    rw [(eq_1_22_of_bounded hk0 hμ z).2]
    push_cast
    ring
  rw [hvar]
  refine ⟨hdiff.const_mul _, fun z hz => ?_⟩
  rw [iteratedDeriv_const_mul_field, hder z hz]
  push_cast
  ring

/-- (TT:1228–1233) `Φ[μ]` is holomorphic on `𝕌`, and `Φ[μ]_{zzz}(z) = -(6/π) ∬_𝕌 \overline{μ(u)}/(ū - z)⁴ d²u`. -/
theorem varPhi_holomorphic {μ : ℂ → ℂ} {k : ℝ} (hk0 : 0 ≤ k) (_hk : k < 1) (hμ : IsBeltramiCoeff μ upperHalf k) :
    DifferentiableOn ℂ (varPhi μ) upperHalf ∧
      ∀ z ∈ upperHalf, iteratedDeriv 3 (varPhi μ) z = -(6 / π) * ∫ u in upperHalf, conj (μ u) / (conj u - z) ^ 4 := by
  exact varPhi_holomorphic_of_bounded hk0 hμ

/-- **(1.23)** (TT:1239). The projection `P : L∞(𝕌) → Ω^{-1,1}(𝕌)` in the model `𝕌`:
`(Pμ)(z) = -(3(z - z̄)²/π) ∬_𝕌 μ(u)/(u - z̄)⁴ d²u`. -/
def harmonicProjU (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(3 * (z - conj z) ^ 2 / π) * ∫ u in upperHalf, μ u / (u - conj z) ^ 4

/-- `μ ∈ Ω^{-1,1}(𝕌)` with `μ(z) = ((z - z̄)²/2) \overline{φ(z)}` (TT:1242): `φ` is holomorphic on `𝕌` with
`sup_𝕌 |(Im z)² φ(z)| < ∞` (i.e. `φ ∈ A∞(𝕌)`). -/
def IsHarmonicU (μ φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ upperHalf ∧ (∃ C, ∀ z ∈ upperHalf, ‖z.im ^ 2 * φ z‖ ≤ C) ∧
    ∀ z ∈ upperHalf, μ z = (z - conj z) ^ 2 / 2 * conj (φ z)


/-- Harmonic Beltrami representatives in the upper-half-plane model are continuous
on that domain (TT:1242, TT:2554). -/
theorem harmonicU_continuousOn {μ φ : ℂ → ℂ} (hμ : IsHarmonicU μ φ) :
    ContinuousOn μ upperHalf := by
  have hc : Continuous (fun z : ℂ => (z - conj z) ^ 2 / 2) := by fun_prop
  exact (hc.continuousOn.mul
    (Complex.continuous_conj.comp_continuousOn hμ.1.continuousOn)).congr hμ.2.2

/-- The A-infinity bound in `IsHarmonicU` gives a nonnegative uniform bound for
the Beltrami representative (TT:1242, TT:2554). -/
theorem harmonicU_bounded {μ φ : ℂ → ℂ} (hμ : IsHarmonicU μ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ upperHalf, ‖μ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hμ.2.1
  refine ⟨max 0 (2 * C), le_max_left _ _, ?_⟩
  intro z hz
  have hn : ‖μ z‖ = 2 * ‖z.im ^ 2 * φ z‖ := by
    rw [hμ.2.2 z hz, Complex.sub_conj]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, mul_pow]
    norm_num
    ring
  rw [hn]
  exact (mul_le_mul_of_nonneg_left (hC z hz) (by norm_num)).trans (le_max_right _ _)

/-- (E1) `[W1]` `extU (ε μ) = ε·m₁ + ε̄·m₂`. -/
theorem wr_extU_smul (μ : ℂ → ℂ) (ε : ℂ) :
    extU (fun u => ε * μ u) = fun u => ε * (if 0 < u.im then μ u else 0) +
      conj ε * (if u.im < 0 then conj (μ (conj u)) else 0) := by
  funext u
  unfold extU
  by_cases h1 : 0 < u.im
  · have h2 : ¬ u.im < 0 := by linarith
    simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
  · by_cases h2 : u.im < 0
    · simp only [h1, h2, ↓reduceIte, mul_zero, zero_add, map_mul]
    · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]

/-- (E4) `[W1]` Harmonic Beltrami differentials on `𝕌` are smooth there (feeds E2 for the `IsHarmonicU` items). -/
theorem wr_isHarmonicU_contDiffOn {μ φ : ℂ → ℂ} (hμ : IsHarmonicU μ φ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ upperHalf := by
  have hU : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ upperHalf :=
    (hμ.1.contDiffOn hU).restrict_scalars ℝ
  have hc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => conj (φ z)) upperHalf :=
    Complex.conjCLE.contDiff.comp_contDiffOn hφ
  have hpoly : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => (z - conj z) ^ 2 / 2) :=
    ((contDiff_id.sub Complex.conjCLE.contDiff).pow 2).div_const 2
  exact (hpoly.contDiffOn.mul hc).congr fun z hz => hμ.2.2 z hz



/-- `extU (ε μ)` is a Beltrami coefficient on `ℂ` with bound `‖ε‖ k`. -/
theorem e124c_extU_beltrami {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hμ : IsBeltramiCoeff μ upperHalf k) (ε : ℂ) :
    IsBeltramiCoeff (extU fun y => ε * μ y) univ (‖ε‖ * k) := by
  have hmU : MeasurableSet upperHalf := measurableSet_lt measurable_const Complex.measurable_im
  have hmL : MeasurableSet {z : ℂ | z.im < 0} := measurableSet_lt Complex.measurable_im measurable_const
  have hpre : conj ⁻¹' upperHalf = {z : ℂ | z.im < 0} := by
    ext z
    simp [upperHalf, Complex.conj_im]
  have hmp : MeasurePreserving conj (volume.restrict {z : ℂ | z.im < 0}) (volume.restrict upperHalf) := by
    have := gzE_conj_measurePreserving.restrict_preimage hmU
    rwa [hpre] at this
  have hsplit : extU (fun y => ε * μ y) =
      fun u => upperHalf.indicator (fun y => ε * μ y) u +
        {z : ℂ | z.im < 0}.indicator (fun y => conj (ε * μ (conj y))) u := by
    funext u
    by_cases h1 : 0 < u.im
    · have h2 : ¬ u.im < 0 := not_lt.2 h1.le
      have h1' : u ∈ upperHalf := h1
      simp [extU, h1, h2, h1']
    · have h1' : u ∉ upperHalf := h1
      by_cases h2 : u.im < 0
      · simp [extU, h1, h2, indicator_of_notMem h1']
      · simp [extU, h1, h2, indicator_of_notMem h1']
  have hA : AEStronglyMeasurable (fun y => ε * μ y) (volume.restrict upperHalf) := hμ.1.const_mul ε
  have hB : AEStronglyMeasurable (fun y => conj (ε * μ (conj y))) (volume.restrict {z : ℂ | z.im < 0}) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (hA.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
  refine ⟨?_, ?_⟩
  · rw [Measure.restrict_univ, hsplit]
    exact ((aestronglyMeasurable_indicator_iff hmU).2 hA).add ((aestronglyMeasurable_indicator_iff hmL).2 hB)
  · rw [Measure.restrict_univ]
    have hU := (ae_restrict_iff' hmU).1 hμ.2
    have hL : ∀ᵐ u, u ∈ {z : ℂ | z.im < 0} → ‖μ (conj u)‖ ≤ k :=
      (ae_restrict_iff' hmL).1 (hmp.quasiMeasurePreserving.ae hμ.2)
    filter_upwards [hU, hL] with u hu hl
    show ‖extU (fun y => ε * μ y) u‖ ≤ ‖ε‖ * k
    unfold extU
    by_cases h1 : 0 < u.im
    · rw [ite_eq_left h1, norm_mul]
      exact mul_le_mul_of_nonneg_left (hu h1) (norm_nonneg _)
    · rw [ite_eq_right h1]
      by_cases h2 : u.im < 0
      · rw [ite_eq_left h2, Complex.norm_conj, norm_mul]
        exact mul_le_mul_of_nonneg_left (hl h2) (norm_nonneg _)
      · rw [ite_eq_right h2, norm_zero]
        positivity

/-- `w_{εμ}` is the symmetric-extension normalized solution `fMuSym (εμ)` of LiZhongQC S33 (the coefficients
`extU` and `symmetricExtension` agree off the real axis). -/
theorem e124_wU_eq_fMuSym {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k) (hμ : IsBeltramiCoeff μ upperHalf k) {ε : ℂ}
    (hε : ‖ε‖ * k < 1) : wU (fun y => ε * μ y) = fMuSym (fun y => ε * μ y) := by
  have hν : IsBeltramiCoeff (fun y => ε * μ y) upperHalf (‖ε‖ * k) :=
    ⟨hμ.1.const_mul ε, hμ.2.mono fun z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)⟩
  obtain ⟨-, hN, -, -⟩ := bg_sym_spec (by positivity) hε hν
  have hreal : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    rw [ae_iff]
    simpa using gzE_volume_im_eq_zero
  have hN' : IsNormalizedSolution (fMuSym (fun y => ε * μ y)) (extU fun y => ε * μ y) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN
    refine ⟨h1, h2, h3, h4, ?_⟩
    filter_upwards [h5, hreal] with z hz hz0
    rw [hz]
    by_cases h1 : 0 < z.im
    · simp [symmetricExtension, extU, h1, not_lt.mpr h1.le]
    · have h2 : z.im < 0 := lt_of_le_of_ne (not_lt.mp h1) hz0
      simp [symmetricExtension, extU, h1, h2]
  exact QCV.qcv_ns_eq (by positivity) hε (e124c_extU_beltrami hk hμ ε) hN'

theorem vf_zero_extension_coeff {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) :
    IsBeltramiCoeff (upperHalf.indicator μ) univ k := by
  have hm := measurableSet_upperHalf_aux
  constructor
  · rw [Measure.restrict_univ]
    exact (aestronglyMeasurable_indicator_iff hm).mpr hμ.1
  · rw [Measure.restrict_univ]
    have hb := (ae_restrict_iff' hm).mp hμ.2
    filter_upwards [hb] with u hu
    by_cases h : u ∈ upperHalf
    · rw [indicator_of_mem h]; exact hu h
    · rw [indicator_of_notMem h, norm_zero]; exact hk


theorem vf_varF_eq_ahVar {μ : ℂ → ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hμ : IsBeltramiCoeff μ upperHalf k) : varF μ = ahVar (upperHalf.indicator μ) := by
  funext z
  rw [(eq_1_22_of_bounded hk hμ z).1]
  unfold ahVar
  have hi : (fun u => upperHalf.indicator μ u * ahKer z u) =
      upperHalf.indicator (fun u => μ u * ahKer z u) := by
    funext u
    by_cases hu : u ∈ upperHalf <;> simp [hu]
  rw [hi, integral_indicator measurableSet_upperHalf_aux]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro u
  unfold kernelRU ahKer
  ring

end TakhtajanTeo
