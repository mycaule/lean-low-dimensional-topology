module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceFromMixedVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceReferenceAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicIntegralFirstVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInnerPrincipalValue
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonOuterPrincipalValue
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSesquilinearAbsolute
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals
public import LowDimensionalTopology.Statements.Teichmuller.WeilPeterssonPrincipalValueSecondVariation

/-!
# The original full principal-value second variation

The actual scalar analytic producer supplies the base source identity.
Canonical harmonic jets supply the original first variations on every
actual deformed reference, and fixed-reference smoothness is transported
by the proved inverse-reference formula. The unchanged full source
identity then follows from the established actual curvature covariance.
All principal-value and ordinary-integral convergence blocks use their
existing producers in the original order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp

/-- The original principal-value second-variation predicate follows from
the actual scalar source producer, with only the existing smoothing,
local smoothness, commutator, classical curvature and deformed-reference
curvature naturality premises retained. -/
theorem nativeWeilPeterssonPrincipalValueSecondVariation
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (hclassical :
      Unproved.Teichmuller.FiniteKahlerCoordinateContract.ClassicalFiniteKahlerCoordinateCurvature)
    (hnat : Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth) :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonPrincipalValueSecondVariation
      R hp hg hgenus hΓ hfree hsmooth := by
  have hjets : Unproved.Teichmuller.CanonicalHarmonicEichlerJets.{0} :=
    HarmonicFirstVariation.canonicalHarmonicEichlerJets.{0}
  have hvariation : ∀ ν : Ball Γ,
      Unproved.Teichmuller.WeilPeterssonHarmonicIntegralFirstVariation
        (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth := by
    intro ν
    exact nativeWeilPeterssonHarmonicIntegralFirstVariation
      (Y ν) (hpY ν) hg (hY ν) (deformedGroup_spec hΓ ν).1 (hfY ν) hsmooth hjets
  intro a ν P F hF
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v z ξ
    exact nativeWeilPetersson_inner_principalValueExists
      R hp hg hgenus hΓ hfree hsmooth ν P F hF v z ξ
  · intro u v ζ z
    exact nativeWeilPetersson_sesquilinearIntegralExists
      R hp hg hgenus hΓ hfree hsmooth ν P F hF u v ζ z
  · intro u v w s
    exact nativeWeilPetersson_four_integrable
      R hp hg hgenus hΓ hfree hsmooth ν P F hF u v w s
  · intro u v z ζ
    exact nativeWeilPetersson_outer_principalValueExists
      R hp hg hgenus hΓ hfree hsmooth ν P F hF u v z ζ
  · intro u v w s
    refine nativeWeilPeterssonLoweredContraction_eq_sourceFour_of_deformedBaseIdentities
      R hp hg hgenus hΓ hfree hsmooth hWP hvariation hjets hclassical hnat ?_
      a ν P F hF u v w s
    intro ρ P₀ F₀ hF₀ μ₀ u' v' w' s'
    have hWPρ := nativeWeilPeterssonLocalCoefficientSmoothness_deformedReference
      R hp hg hgenus hΓ hfree hsmooth ρ hWP
    exact nativeWeilPeterssonBaseLoweredContraction_eq_sourceFour_of_mixed_variation
      (Y ρ) (hpY ρ) hg (hY ρ) (deformedGroup_spec hΓ ρ).1 (hfY ρ) hsmooth
      hWPρ (hvariation ρ) hjets hcomm P₀ F₀ hF₀ u' v' w' s'

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
