module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBookCurvatureSigns
public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalCauchyCommutatorDifferentiation

/-!
# Principal-value second variation from reference curvature naturality

The proved conformal Cauchy commutator supplies the ordinary differentiation
step in the actual scalar source argument. Smoothing, local coefficient
smoothness, classical coordinate curvature and reference curvature naturality
remain explicit in the resulting principal-value second variation.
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

/-- The original full principal-value second variation follows from local
coefficient smoothness, classical coordinate curvature and actual reference
curvature naturality, using the proved conformal Cauchy commutator. -/
theorem nativeWeilPeterssonPrincipalValueSecondVariation_of_referenceNaturality
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth) :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth := by
  exact nativeWeilPeterssonPrincipalValueSecondVariation
    R hp hg hgenus hΓ hfree hsmooth hWP
    LowDimensionalTopology.Geometry.Quasiconformal.conformalCauchyCommutatorDifferentiation
    hclassical hnat

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth

/-- The original scalar, directional Ricci and holomorphic sectional
curvatures are strictly negative under local coefficient smoothness,
classical coordinate curvature and actual reference curvature naturality. -/
theorem nativeWeilPeterssonBookCurvatures_strictly_negative_of_referenceNaturality
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth)
    (q : TeichmullerSpace.{0,0} R) :
    letI := C
    (nativeWeilPeterssonBookScalar R hp hg hgenus hΓ hfree hsmooth q < 0) ∧
    ∀ v : TangentSpace RI q, v ≠ 0 →
      nativeWeilPeterssonBookDirectionalRicci R hp hg hgenus hΓ hfree hsmooth q v < 0 ∧
      nativeWeilPeterssonBookHolomorphicSectional R hp hg hgenus hΓ hfree hsmooth q v < 0 := by
  exact nativeWeilPeterssonBookCurvatures_strictly_negative_of_originalSecondVariation
    R hp hg hgenus hΓ hfree hsmooth hWP
    LowDimensionalTopology.Geometry.Quasiconformal.conformalCauchyCommutatorDifferentiation
    hclassical hnat q

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
