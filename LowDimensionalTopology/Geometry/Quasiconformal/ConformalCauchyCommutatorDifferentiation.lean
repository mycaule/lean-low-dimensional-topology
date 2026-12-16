module

public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalCauchyCommutatorDomination
public import LowDimensionalTopology.External.LiZhongQC.Ch03.S15_Distortion

/-!
# Differentiating the original ordinary conformal Cauchy commutator

The two given ordinary first-order integrals are combined before
differentiation. A diagonal-filled kernel supplies holomorphic slices;
the actual first-order integrands and a compact local bound dominate their
derivatives. The original planar L2 assumptions identify the derivative
integrand with the displayed regular conformal kernel almost everywhere.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set Metric Filter MeasureTheory Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Quasiconformal

open LiZhongQC

/-- The original fixed-map conformal Cauchy commutator has its actual
pointwise derivative under exactly the registered hypotheses. -/
theorem conformalCauchyCommutatorDifferentiation :
    ∀ (F h : ℂ → ℂ) (a : ℂ),
      IsKQCNormalizedPlane F 3 → DifferentiableOn ℂ F upperHalf → a ∈ lowerHalf →
        MemLp h 2 (volume : Measure ℂ) → ContDiffOn ℝ 1 h upperHalf →
        (∀ y ∉ upperHalf, h y = 0) →
        (∀ ξ : ℍ, Integrable
          (fun y : ℂ => h y * (1 / (y - ξ) - 1 / (y - a))) volume) →
        (∀ ξ : ℍ, IntegrableOn
          (fun y : ℂ => h y * deriv F y / (F y - F ξ)) upperHalf) →
        ∀ x : ℍ,
          MemLp (upperHalf.indicator (fun y : ℂ =>
            deriv F x * deriv F y / (F x - F y) ^ 2 - 1 / ((x : ℂ) - y) ^ 2))
            2 (volume : Measure ℂ) →
          let U := fun v : ℂ => -(1 / Real.pi : ℂ) *
            ∫ y : ℂ in upperHalf, h y * deriv F y / (F y - F v)
          let P := fun v : ℂ => -(1 / Real.pi : ℂ) *
            ∫ y : ℂ, h y * (1 / (y - v) - 1 / (y - a))
          DifferentiableAt ℝ (fun v : ℂ => U v - P v) (x : ℂ) ∧
            dz (fun v : ℂ => U v - P v) x = -(1 / Real.pi : ℂ) *
              ∫ y : ℂ in upperHalf, h y *
                (deriv F x * deriv F y / (F x - F y) ^ 2 - 1 / ((x : ℂ) - y) ^ 2) := by
  intro F h a hF he ha hh₂ hh₁ hsupp hOrd hPull x hR
  have hhom : IsHomeomorphOnto F univ univ := by
    simpa only [hF.2.1] using hF.1.2.2.1
  obtain ⟨e, rfl⟩ := s13x_de_exists_homeomorph hhom
  let μ : Measure ℂ := volume.restrict upperHalf
  let G : ℂ → ℂ → ℂ := fun v y => h y * (conformalCauchyDifference e v y + 1 / (y - a))
  let U : ℂ → ℂ := fun v => -(1 / Real.pi : ℂ) *
    ∫ y : ℂ in upperHalf, h y * deriv e y / (e y - e v)
  let P : ℂ → ℂ := fun v => -(1 / Real.pi : ℂ) *
    ∫ y : ℂ, h y * (1 / (y - v) - 1 / (y - a))
  let I : ℂ → ℂ := fun v => -(1 / Real.pi : ℂ) * ∫ y : ℂ, G v y ∂μ
  let Rₓ : ℂ → ℂ := fun y =>
    deriv e x * deriv e y / (e x - e y) ^ 2 - 1 / ((x : ℂ) - y) ^ 2
  change DifferentiableAt ℝ (fun v : ℂ => U v - P v) (x : ℂ) ∧
    dz (fun v : ℂ => U v - P v) x =
      -(1 / Real.pi : ℂ) * ∫ y : ℂ in upperHalf, h y * Rₓ y
  have hEq (v : ℍ) : G v =ᵐ[μ] fun y : ℂ =>
      h y * deriv e y / (e y - e v) - h y * (1 / (y - v) - 1 / (y - a)) := by
    filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet,
      μ.ae_ne (v : ℂ)] with y hy hyv
    change h y * (conformalCauchyDifference e v y + 1 / (y - a)) = _
    rw [conformalCauchyDifference_of_ne hyv.symm (fun h => hyv.symm (e.injective h))]
    ring
  have hGi (v : ℍ) : Integrable (G v) μ :=
    ((hPull v).sub (hOrd v).integrableOn).congr (hEq v).symm
  have hOrdValue (v : ℍ) :
      (∫ y : ℂ in upperHalf, h y * (1 / (y - v) - 1 / (y - a))) =
      ∫ y : ℂ, h y * (1 / (y - v) - 1 / (y - a)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hsupp y hy, zero_mul]
  have hValue (v : ℍ) : I v = U v - P v := by
    dsimp only [I, U, P]
    rw [integral_congr_ae (hEq v), integral_sub (hPull v) (hOrd v).integrableOn,
      hOrdValue v]
    ring
  have hR₂ : MemLp Rₓ 2 μ :=
    (memLp_indicator_iff_restrict isOpen_upperHalf.measurableSet.nullMeasurableSet).1 hR
  have hProd : Integrable (fun y : ℂ => h y * Rₓ y) μ :=
    (hh₂.restrict upperHalf).integrable_mul hR₂
  have hDerivEq :
      (fun y : ℂ => h y * deriv (fun v : ℂ => conformalCauchyDifference e v y) x) =ᵐ[μ]
        fun y : ℂ => h y * Rₓ y := by
    filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet,
      μ.ae_ne (x : ℂ)] with y hy hyx
    have hd := conformalCauchyDifference_hasDerivAt_of_ne he e.injective.injOn
      x.coe_im_pos hy hyx.symm
    exact congrArg (fun z : ℂ => h y * z) hd.deriv
  have hDeri : Integrable
      (fun y : ℂ => h y * deriv (fun v : ℂ => conformalCauchyDifference e v y) x) μ :=
    hProd.congr hDerivEq.symm
  obtain ⟨δ, hδ, hδUpper, B, hBi, hB⟩ :=
    conformalCauchyCommutator_derivative_majorant e he h hh₁.continuousOn ha x.coe_im_pos
      (hPull x) (hOrd x)
  have hmeas : ∀ᶠ v : ℂ in 𝓝 (x : ℂ), AEStronglyMeasurable (G v) μ := by
    filter_upwards [ball_mem_nhds (x : ℂ) hδ] with v hv
    exact (hGi ⟨v, hδUpper hv⟩).aestronglyMeasurable
  have hdiff : ∀ᵐ y : ℂ ∂μ, ∀ v ∈ ball (x : ℂ) δ,
      HasDerivAt (fun z : ℂ => G z y)
        (h y * deriv (fun z : ℂ => conformalCauchyDifference e z y) v) v := by
    filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet] with y hy
    intro v hv
    have hd := ((conformalCauchyDifference_differentiableOn he e.injective.injOn hy).differentiableAt
      (isOpen_upperHalf.mem_nhds (hδUpper hv))).hasDerivAt
    exact (hd.add_const (1 / (y - a))).const_mul (h y)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := μ) (F := G)
    (F' := fun v y : ℂ => h y * deriv (fun z : ℂ => conformalCauchyDifference e z y) v)
    (bound := B) (ball_mem_nhds (x : ℂ) hδ) hmeas (hGi x) hDeri.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem isOpen_upperHalf.measurableSet] with y hy
      intro v hv
      exact hB v hv y hy)
    hBi hdiff
  have hdI : HasDerivAt I
      (-(1 / Real.pi : ℂ) * ∫ y : ℂ,
        h y * deriv (fun v : ℂ => conformalCauchyDifference e v y) x ∂μ) (x : ℂ) :=
    hint.2.const_mul (-(1 / Real.pi : ℂ))
  have hIeq : (fun v : ℂ => U v - P v) =ᶠ[𝓝 (x : ℂ)] I := by
    filter_upwards [ball_mem_nhds (x : ℂ) hδ] with v hv
    exact (hValue ⟨v, hδUpper hv⟩).symm
  have hd := hdI.congr_of_eventuallyEq hIeq
  refine ⟨hd.differentiableAt.restrictScalars ℝ, ?_⟩
  rw [dz_eq_deriv hd.differentiableAt, hd.deriv]
  exact congrArg (fun z : ℂ => -(1 / Real.pi : ℂ) * z) (integral_congr_ae hDerivEq)

end LowDimensionalTopology.Geometry.Quasiconformal
