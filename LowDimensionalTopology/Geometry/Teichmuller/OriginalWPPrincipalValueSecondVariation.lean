module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceFromMixedVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceReferenceAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerJets
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHarmonicIntegralFirstVariation
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonInnerPrincipalValue
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonOuterPrincipalValue
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSesquilinearAbsolute
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonKernelSquareIntegrals
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels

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

local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp
local notation "E" => Fin (3 * g - 3) → ℂ
local notation "β" => coefficientProjection R hg hgenus hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree
local notation "C4" => nativeWeilPeterssonLoweredContraction R hp hg hgenus hΓ hfree

/-- The original principal-value second variation follows from the actual
scalar source producer and the proved reference curvature transformation. -/
theorem nativeWeilPeterssonPrincipalValueSecondVariation :
    ∀ (a : Geometry.Teichmuller.TeichmullerSpace.{0,0} R) (ν : Ball Γ)
      (P : Geometry.Fuchsian.HalfPlaneFuchsianGroup
        ((deformedGroup hΓ ν).map Geometry.Hyperbolic.realSLMobius))
      (F : Set ℍ) (hF : Geometry.Fuchsian.IsHalfPlaneFundamentalRegion P F),
      ((∀ (v : E) (z ξ : ℍ), SourceKernel.PrincipalValueExists
          (SourceKernel.innerInput (μ ν P F hF v) z) ξ) ∧
        (∀ (u v : E) (ζ z : ℍ), SourceKernel.SesquilinearIntegralExists
          (μ ν P F hF u) (μ ν P F hF v) ζ z) ∧
        (∀ u v w s : E,
          (∀ ζ : ℍ, Integrable (SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
            (μ ν P F hF w) (μ ν P F hF s) ζ) flatArea) ∧
          IntegrableOn (fun ζ => ∫ z : ℍ,
            SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
              (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea) F flatArea)) ∧
      (∀ (u v : E) (z ζ : ℍ), SourceKernel.PrincipalValueExists
        (SourceKernel.outerInput (μ ν P F hF u) (μ ν P F hF v) z) (conj (ζ : ℂ))) ∧
      ∀ u v w s : E,
        C4 a u v w s ((chart a) (β ν.val)) =
          ((12 / Real.pi ^ 5 : ℝ) : ℂ) *
            ∫ ζ in F, ∫ z : ℍ,
              SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
                (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea := by
  intro a ν P F hF
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v z ξ
    exact nativeWeilPetersson_inner_principalValueExists
      R hp hg hgenus hΓ hfree ν P F hF v z ξ
  · intro u v ζ z
    exact nativeWeilPetersson_sesquilinearIntegralExists
      R hp hg hgenus hΓ hfree ν P F hF u v ζ z
  · intro u v w s
    exact nativeWeilPetersson_four_integrable
      R hp hg hgenus hΓ hfree ν P F hF u v w s
  · intro u v z ζ
    exact nativeWeilPetersson_outer_principalValueExists
      R hp hg hgenus hΓ hfree ν P F hF u v z ζ
  · intro u v w s
    refine nativeWeilPeterssonLoweredContraction_eq_sourceFour_of_deformedBaseIdentities
      R hp hg hgenus hΓ hfree ?_
      a ν P F hF u v w s
    intro ρ P₀ F₀ hF₀ μ₀ u' v' w' s'
    exact nativeWeilPeterssonBaseLoweredContraction_eq_sourceFour_of_mixed_variation
      (Y ρ) (hpY ρ) hg (hY ρ) (deformedGroup_spec hΓ ρ).1 (hfY ρ)
      P₀ F₀ hF₀ u' v' w' s'

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
