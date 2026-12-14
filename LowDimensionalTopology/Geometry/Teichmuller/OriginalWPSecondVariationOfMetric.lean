module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSecondVariationOfCommutator
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPReferenceRealCurvatureNaturality

/-!
# Principal-value second variation from the original metric data

The proved real Koszul curvature transformation supplies reference
naturality, and the proved conformal Cauchy commutator supplies the scalar
differentiation step. The original smoothing, local coefficient smoothness
and classical finite Kähler curvature comparison remain explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate ComplexOrder

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

/-- The original full principal-value second variation follows from the
original local coefficient smoothness and classical curvature comparison. -/
theorem nativeWeilPeterssonPrincipalValueSecondVariation_of_metricData
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature) :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth := by
  exact nativeWeilPeterssonPrincipalValueSecondVariation_of_referenceNaturality
    R hp hg hgenus hΓ hfree hsmooth hWP hclassical
    (nativeWeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth

/-- The original scalar, directional Ricci and holomorphic sectional
curvatures are strictly negative under the original local coefficient
smoothness and classical curvature comparison. -/
theorem nativeWeilPeterssonBookCurvatures_strictly_negative_of_metricData
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (q : TeichmullerSpace.{0,0} R) :
    letI := C
    (nativeWeilPeterssonBookScalar R hp hg hgenus hΓ hfree hsmooth q < 0) ∧
    ∀ v : TangentSpace RI q, v ≠ 0 →
      nativeWeilPeterssonBookDirectionalRicci R hp hg hgenus hΓ hfree hsmooth q v < 0 ∧
      nativeWeilPeterssonBookHolomorphicSectional R hp hg hgenus hΓ hfree hsmooth q v < 0 := by
  exact nativeWeilPeterssonBookCurvatures_strictly_negative_of_referenceNaturality
    R hp hg hgenus hΓ hfree hsmooth hWP hclassical
    (nativeWeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth) q

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
