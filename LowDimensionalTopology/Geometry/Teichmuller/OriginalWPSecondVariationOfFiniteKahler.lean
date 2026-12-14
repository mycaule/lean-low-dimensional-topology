module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSecondVariationOfMetric
public import LowDimensionalTopology.Geometry.Teichmuller.ClassicalFiniteKahlerCoordinateCurvature

/-!
# Original principal-value variation with the finite comparison supplied

The proved finite Kähler theorem supplies the classical comparison in the
existing full principal-value and strict book-curvature conclusions.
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

/-- The full original principal-value second variation with the finite
curvature comparison proved internally. -/
theorem nativeWeilPeterssonPrincipalValueSecondVariation_of_localData
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth) :
    Unproved.Teichmuller.WeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth :=
  nativeWeilPeterssonPrincipalValueSecondVariation_of_metricData
    R hp hg hgenus hΓ hfree hsmooth hWP classicalFiniteKahlerCoordinateCurvature

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth

/-- The original scalar, directional Ricci and holomorphic sectional
curvature conclusions with the finite comparison proved internally. -/
theorem nativeWeilPeterssonBookCurvatures_strictly_negative_of_localData
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (q : TeichmullerSpace.{0,0} R) :
    letI := C
    (nativeWeilPeterssonBookScalar R hp hg hgenus hΓ hfree hsmooth q < 0) ∧
    ∀ v : TangentSpace RI q, v ≠ 0 →
      nativeWeilPeterssonBookDirectionalRicci R hp hg hgenus hΓ hfree hsmooth q v < 0 ∧
      nativeWeilPeterssonBookHolomorphicSectional R hp hg hgenus hΓ hfree hsmooth q v < 0 :=
  nativeWeilPeterssonBookCurvatures_strictly_negative_of_metricData
    R hp hg hgenus hΓ hfree hsmooth hWP classicalFiniteKahlerCoordinateCurvature q

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
