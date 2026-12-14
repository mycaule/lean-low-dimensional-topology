module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPPrincipalValueSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonDiagonalControlFromSecondVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBookCurvatureSigns

/-!
# The original book curvature signs from the actual second variation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate ComplexOrder

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp

/-- The original scalar, directional Ricci and holomorphic sectional
curvatures are strictly negative. The actual analytic producers supply
the first and second variations, jets and diagonal control locally. -/
theorem nativeWeilPeterssonBookCurvatures_strictly_negative_of_originalSecondVariation
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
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
  let := C
  have hjets : Unproved.Teichmuller.CanonicalHarmonicEichlerJets.{0} :=
    HarmonicFirstVariation.canonicalHarmonicEichlerJets.{0}
  have hvariation : ∀ ν : Ball Γ,
      Unproved.Teichmuller.WeilPeterssonHarmonicIntegralFirstVariation
        (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth := by
    intro ν
    exact nativeWeilPeterssonHarmonicIntegralFirstVariation
      (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth hjets
  have hPV : LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth :=
    nativeWeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth hWP hcomm hclassical hnat
  have hDiag := nativeWeilPeterssonDiagonalKernelControl_of_secondVariation
    R hp hg hgenus hΓ hfree hsmooth hPV
  exact nativeWeilPeterssonBookCurvatures_strictly_negative
    R hp hg hgenus hΓ hfree hsmooth hclassical hWP hvariation hjets hPV hDiag q

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
