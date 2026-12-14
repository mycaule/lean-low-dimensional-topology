module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricDivergenceMetric
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenFlux
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricLieExistence

/-!
# Intrinsic scalar flux and local divergence contractions

The scalar Gram-density flux is half the contraction of the metric with
its actual native Lie derivative. This identifies its values in different
original charts without differentiating transition Jacobians. The local
tensor-divergence coefficients therefore pair consistently with every
actual native smooth vector field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces OriginalMetricGreen
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The literal scalar flux in the original positive Gram density. -/
def metricVectorDivergenceLocal (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → ℂ → ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun V z =>
    let μ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
    (μ z)⁻¹ * ∑ j : Fin 2, fderiv ℝ
      (fun w => μ w * vectorCoefficient R.toRiemannSurface e V w j) z
      (Complex.basisOneI j)

/-- The scalar weighted flux is half the contraction with the actual native
metric Lie tensor. No global tensor-divergence input is used. -/
theorem metricVectorDivergenceLocal_eq_nativeLiePairing
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
        (z : ℂ) (_ : z ∈ e.val.target),
      metricVectorDivergenceLocal R g e V z = (1 / 2 : ℝ) *
        metricTensorPointwisePairing R g g.toSymmetricTwoTensor
          (SmoothSurfaceMetric.originalNativeMetricLie R g V) (e.val.symm z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V z hz
  have hflux := localCoefficient_coordinate_flux R g e V V
    (SmoothSurfaceMetric.originalNativeMetricLie R g V) g.toSymmetricTwoTensor
    (SmoothSurfaceMetric.originalNativeMetricLie_hasOriginalCoordinates R g V)
    (fun x => (metricRaisedTensor_metric R g x (V.toFun x)).symm) z hz
  simp only [metricTensorDivergenceLocalCoefficient_metric R g e _ z hz,
    zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hflux
  let μ : ℝ := Real.sqrt (gramMatrix R g e z).det
  have hμ : μ ≠ 0 := (Real.sqrt_pos.mpr (gramMatrix_det_pos R g e z hz)).ne'
  unfold metricVectorDivergenceLocal
  apply mul_left_cancel₀ hμ
  rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  linarith only [hflux]

/-- The scalar weighted flux has the same value in every original chart
containing the same point. -/
theorem metricVectorDivergenceLocal_chart_independent
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e f : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
        (x : X) (_ : x ∈ e.val.source) (_ : x ∈ f.val.source),
      metricVectorDivergenceLocal R g e V (e.val x) =
        metricVectorDivergenceLocal R g f V (f.val x) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V x he hf
  rw [metricVectorDivergenceLocal_eq_nativeLiePairing R g e V _ (e.val.map_source he),
    metricVectorDivergenceLocal_eq_nativeLiePairing R g f V _ (f.val.map_source hf),
    e.val.left_inv he, f.val.left_inv hf]

/-- Each local tensor-divergence contraction is the scalar flux of the
actual raised field minus half the original native Lie pairing. -/
theorem localCoefficient_pairing_eq_nativeLiePairing
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (_ : ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x))
      (z : ℂ) (_ : z ∈ e.val.target),
      (∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i z *
        vectorCoefficient R.toRiemannSurface e V z i) =
        metricVectorDivergenceLocal R g e W z - (1 / 2 : ℝ) *
          metricTensorPointwisePairing R g h
            (SmoothSurfaceMetric.originalNativeMetricLie R g V) (e.val.symm z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V W hW z hz
  have hflux := localCoefficient_coordinate_flux R g e V W
    (SmoothSurfaceMetric.originalNativeMetricLie R g V) h
    (SmoothSurfaceMetric.originalNativeMetricLie_hasOriginalCoordinates R g V) hW z hz
  let μ : ℝ := Real.sqrt (gramMatrix R g e z).det
  have hμ : μ ≠ 0 := (Real.sqrt_pos.mpr (gramMatrix_det_pos R g e z hz)).ne'
  unfold metricVectorDivergenceLocal
  apply mul_left_cancel₀ hμ
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  linarith only [hflux]

/-- The literal local divergence expressions pair equally on every overlap
with each native smooth vector field, for the same arbitrary metric and tensor. -/
theorem localCoefficient_pairing_chart_independent
    (g : SmoothSurfaceMetric R.toRiemannSurface) (h : SmoothSymmetricTwoTensor R)
    (e f : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
        (x : X) (_ : x ∈ e.val.source) (_ : x ∈ f.val.source),
      (∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i (e.val x) *
        vectorCoefficient R.toRiemannSurface e V (e.val x) i) =
      ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h f i (f.val x) *
        vectorCoefficient R.toRiemannSurface f V (f.val x) i := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V x he hf
  obtain ⟨W, hW⟩ := exists_raised_vectorField R g h V
  rw [localCoefficient_pairing_eq_nativeLiePairing R g h e V W hW _ (e.val.map_source he),
    localCoefficient_pairing_eq_nativeLiePairing R g h f V W hW _ (f.val.map_source hf),
    e.val.left_inv he, f.val.left_inv hf,
    metricVectorDivergenceLocal_chart_independent R g e f W x he hf]

end LowDimensionalTopology.Geometry.Teichmuller
