module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricTensorDivergence
public import LowDimensionalTopology.Geometry.Teichmuller.MetricCoordinateFlux
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenMatrices
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenDirectional
public import Mathlib.Tactic.FinCases

/-!
# The full original-metric coordinate flux

The existing Lie and positive-divergence coordinate laws combine by the
ordinary product rule. All matrix entries and derivatives are those of the
same original metric and the same given native tensor and vector field.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

def greenScalar (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) →
      SmoothSymmetricTwoTensor R → SmoothSymmetricTwoTensor R → X → ℝ :=
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  fun V L h x => metricTensorPointwisePairing R g h L x +
    2 * (metricTensorDivergence R g h).toFun x (V.toFun x)

theorem greenScalar_continuous (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R), Continuous (greenScalar R g V L h) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V L h
  exact (continuous_metricTensorPointwisePairing R g h L).add
    (continuous_const.mul
      (contMDiff_original_covector_vectorField_apply R
        (metricTensorDivergence R g h) V).continuous)

/-- The prescribed coordinate laws give exactly twice the weighted flux
divergence, with the positive-divergence sign fixed by the original contract. -/
theorem greenScalar_coordinate_flux (g : SmoothSurfaceMetric R.toRiemannSurface)
    (e : OriginalComplexChart R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ (V W : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X))
      (L h : SmoothSymmetricTwoTensor R)
      (_ : HasOriginalMetricLieCoordinates R g V L)
      (_ : ∀ x, W.toFun x = metricRaisedTensor R g h x (V.toFun x))
      (z : ℂ) (_ : z ∈ e.val.target),
      let μ : ℂ → ℝ := fun w => Real.sqrt (gramMatrix R g e w).det
      μ z * greenScalar R g V L h (e.val.symm z) =
        2 * ∑ j : Fin 2, fderiv ℝ
          (fun w => μ w * vectorCoefficient R.toRiemannSurface e W w j) z
          (Complex.basisOneI j) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  dsimp only
  intro V W L h hL hW z hz
  have hδV : (metricTensorDivergence R g h).toFun (e.val.symm z)
      (V.toFun (e.val.symm z)) =
      ∑ i : Fin 2, metricTensorDivergenceLocalCoefficient R g h e i z *
        vectorCoefficient R.toRiemannSurface e V z i := by
    rw [vector_expansion R.toRiemannSurface e V z hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [metricTensorDivergence_coordinates R g h e z hz i]
    exact mul_comm _ _
  have hflux := localCoefficient_coordinate_flux R g e V W L h hL hW z hz
  simpa only [greenScalar, hδV] using hflux

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
