module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalInfinitesimalDistanceDescent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFinslerPathLength

/-!
# Original infinitesimal functions on actual projection derivatives

Supply the proved distance-descent theorem to the existing original
coefficient and tangent interpretations. The existing conditional APIs and
the original path-length and cotangent constructions are preserved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hP" => canonicalHandleGroupPresentation g
local notation "E" => Fin (3 * g - 3) → ℂ

/-- Every actual coefficient presentation gives the original infinitesimal
function in its actual Bers tangent direction. -/
theorem originalInfinitesimalFunctionInBersFrame_projection_eq
    (ξ : Ball Γ) (η : Space Γ) :
    originalInfinitesimalFunctionInBersFrame R hg hgenus hΓ hfree hp
      (coefficientProjectionBall R hg hgenus hP hΓ hfree hp ξ)
      (nonzeroBersDerivative R hp hg hgenus hΓ ξ η) =
        coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η :=
  originalInfinitesimalFunctionInBersFrame_projection R hg hgenus hΓ hfree hp
    (originalInfinitesimalDistanceDescent R hg hgenus hΓ hfree hp) ξ η

variable (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth

/-- The actual original tangent function agrees with the distance variation
on the actual coefficient-projection derivative. -/
theorem originalInfinitesimalTangentFunction_projection_derivative_eq
    (ξ : Ball Γ) (η : Space Γ) :
    letI := C
    originalInfinitesimalTangentFunction R hg hgenus hΓ hfree hp hsmooth
      (coefficientProjection R hg hgenus hP hΓ hfree hp ξ.val)
      (mfderiv 𝓘(ℂ, Space Γ) 𝓘(ℂ, E)
        (coefficientProjection R hg hgenus hP hΓ hfree hp) ξ.val η) =
          coefficientInfinitesimalTeichmullerFunction R hg hgenus hΓ hfree hp ξ η :=
  originalInfinitesimalTangentFunction_projection_derivative R hg hgenus hΓ hfree hp hsmooth
    (originalInfinitesimalDistanceDescent R hg hgenus hΓ hfree hp) ξ η

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
