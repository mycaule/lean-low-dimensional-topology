module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPAnalyticControls
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonRicciExpressionSign

/-!
# Strict signs of the original WP coordinate expressions

The actual second variation and its derived analytic controls give the
strict sectional, directional Ricci and scalar expression signs. The
metric, chart and original-region hypotheses are those of the existing
expression theorems, with no caller-supplied kernel controls.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami LiZhongQC NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "β" => coefficientProjection R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth
local notation "hSecond" => nativeWeilPeterssonPrincipalValueSecondVariation
  R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat
local notation "hDiagonal" => nativeWeilPeterssonDiagonalKernelControl
  R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat
local notation "hMixed" => nativeWeilPeterssonMixedKernelControl
  R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat

include hWP hcomm hclassical hnat

/-- Every nonzero original coordinate direction has a strictly negative
sectional expression under the actual proved second variation. -/
theorem nativeWeilPeterssonSectionalExpression_re_neg_of_actual_secondVariation
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (v : E) (hv : v ≠ 0) :
    (nativeWeilPeterssonHolomorphicSectionalExpression
      R hp hg hgenus hΓ hfree hsmooth a v ((chart a) (β ν.val))).re < 0 := by
  exact nativeWeilPeterssonSectionalExpression_re_neg
    R hp hg hgenus hΓ hfree hsmooth hSecond a ν P F hF hDiagonal v hv

/-- Every nonzero original coordinate direction has a strictly negative
directional Ricci expression, using the produced analytic controls. -/
theorem nativeWeilPeterssonDirectionalRicciExpression_re_neg_of_actual_secondVariation
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (v : E) (hv : v ≠ 0) :
    (nativeWeilPeterssonDirectionalRicciExpression
      R hp hg hgenus hΓ hfree hsmooth a v ((chart a) (β ν.val))).re < 0 := by
  exact nativeWeilPeterssonDirectionalRicciExpression_re_neg
    R hp hg hgenus hΓ hfree hsmooth a ν P F hF hSecond hMixed hDiagonal v hv

/-- The original inverse-Hermitian scalar expression has strictly negative
real part, using the same second variation and analytic controls. -/
theorem nativeWeilPeterssonScalarExpression_re_neg_of_actual_secondVariation
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    (nativeWeilPeterssonScalarExpression R hp hg hgenus hΓ hfree hsmooth
      a ((chart a) (β ν.val))).re < 0 := by
  exact nativeWeilPeterssonScalarExpression_re_neg
    R hp hg hgenus hΓ hfree hsmooth a ν P F hF hSecond hMixed hDiagonal

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
