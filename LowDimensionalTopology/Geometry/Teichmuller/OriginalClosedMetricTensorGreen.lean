module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenIntegration

/-!
# The exact original-metric closed-surface tensor Green identity

The positive divergence remains the explicit independent prerequisite in the
original contract. Its prescribed coordinate law and the given full metric
Lie law combine into the genuine weighted flux of the same raised tensor.
Compact-support integration by parts in the original charts, followed by the
existing smooth partition of unity, proves the formal-adjoint identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen
universe u

/-- The unchanged registered Green identity follows from its existing explicit
positive-divergence premise, for every prescribed original metric-area measure. -/
theorem originalClosedMetricTensorGreen :
    LowDimensionalTopology.Unproved.Teichmuller.OriginalClosedMetricTensorGreen.{u} := by
  intro X _ R g harea hdiv
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : CompactSpace X := R.compactSpace
  let μ : Measure X := harea.exists.choose
  let : IsFiniteMeasure μ := harea.exists.choose_spec.1
  change ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
    (L h : SmoothSymmetricTwoTensor R), HasOriginalMetricLieCoordinates R g V L →
      metricTensorL2Pairing R g harea h L =
        -2 * ∫ x : X, (metricTensorDivergence R g hdiv h).toFun x (V.toFun x) ∂μ
  intro V L h hL
  obtain ⟨W, hW⟩ := exists_raised_vectorField R g h V
  let F := greenScalar R g hdiv V L h
  have hF : Continuous F := greenScalar_continuous R g hdiv V L h
  have hflux (e : OriginalComplexChart R.toRiemannSurface) (z : ℂ)
      (hz : z ∈ e.val.target) :
      metricAreaDensity g e z * F (e.val.symm z) =
        2 * ∑ j : Fin 2, fderiv ℝ
          (fun w => metricAreaDensity g e w *
            vectorCoefficient R.toRiemannSurface e W w j) z (Complex.basisOneI j) := by
    let ρ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
    have hnear : ρ =ᶠ[𝓝 z] metricAreaDensity g e := by
      filter_upwards [e.val.open_target.mem_nhds hz] with w hw
      exact sqrt_gramMatrix_det R g e w hw
    have hd (j : Fin 2) :
        fderiv ℝ (fun w => ρ w * vectorCoefficient R.toRiemannSurface e W w j) z =
          fderiv ℝ (fun w => metricAreaDensity g e w *
            vectorCoefficient R.toRiemannSurface e W w j) z := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hnear] with w hw
      rw [hw]
    calc
      metricAreaDensity g e z * F (e.val.symm z) = ρ z * F (e.val.symm z) := by
        exact congrArg (fun t : ℝ => t * F (e.val.symm z))
          (sqrt_gramMatrix_det R g e z hz).symm
      _ = 2 * ∑ j : Fin 2, fderiv ℝ
          (fun w => ρ w * vectorCoefficient R.toRiemannSurface e W w j) z
          (Complex.basisOneI j) := greenScalar_coordinate_flux R g hdiv e V W L h hL hW z hz
      _ = _ := by simp only [hd]
  have hzero : (∫ x, F x ∂μ) = 0 :=
    integral_eq_zero_of_coordinate_flux R g harea F hF W hflux
  have hi := integrable_metricTensorPointwisePairing R g harea h L
  have hδ : Integrable
      (fun x => (metricTensorDivergence R g hdiv h).toFun x (V.toFun x)) μ := by
    have hc := (contMDiff_original_covector_vectorField_apply R
      (metricTensorDivergence R g hdiv h) V).continuous
    have ht := ContinuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ
      hc.continuousOn (μ := μ)
    simpa only [IntegrableOn, Measure.restrict_univ] using ht
  change (∫ x, metricTensorPointwisePairing R g h L x +
    2 * (metricTensorDivergence R g hdiv h).toFun x (V.toFun x) ∂μ) = 0 at hzero
  rw [integral_add hi (hδ.const_mul 2), integral_const_mul] at hzero
  change (∫ x, metricTensorPointwisePairing R g h L x ∂μ) = _
  linarith

end LowDimensionalTopology.Geometry.Teichmuller
