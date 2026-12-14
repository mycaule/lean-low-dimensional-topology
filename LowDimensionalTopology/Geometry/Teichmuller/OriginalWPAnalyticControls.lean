module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPPrincipalValueSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonDiagonalControlFromSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonMixedKernelDerivation

/-!
# Analytic controls from the original principal-value second variation

The proved second variation supplies the diagonal and mixed controls for
the same native WP metric and coefficient functions. Its canonical jets
and first variations are supplied internally; only the existing smoothing,
local smoothness, commutator, curvature naturality and classical curvature premises remain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

/-- The diagonal kernel control follows from the actual second variation,
without a caller-supplied principal-value or diagonal-control premise. -/
theorem nativeWeilPeterssonDiagonalKernelControl
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth) :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonDiagonalKernelControl
      R hp hg hgenus hΓ hfree hsmooth := by
  exact nativeWeilPeterssonDiagonalKernelControl_of_secondVariation
    R hp hg hgenus hΓ hfree hsmooth
    (nativeWeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat)

/-- The mixed kernel control uses the actual second variation and its
derived diagonal control, with the original coefficient representatives. -/
theorem nativeWeilPeterssonMixedKernelControl
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth) :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonMixedKernelControl
      R hp hg hgenus hΓ hfree hsmooth := by
  have hvariation := nativeWeilPeterssonPrincipalValueSecondVariation
    R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat
  have hdiag := nativeWeilPeterssonDiagonalKernelControl_of_secondVariation
    R hp hg hgenus hΓ hfree hsmooth hvariation
  exact nativeWeilPeterssonMixedKernelControl_of_secondVariation_diagonal
    R hp hg hgenus hΓ hfree hsmooth hvariation hdiag

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
