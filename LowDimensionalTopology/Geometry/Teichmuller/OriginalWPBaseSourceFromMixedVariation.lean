module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPBaseSourceAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPLineMixedSource
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceRegionTransfer
public import LowDimensionalTopology.Geometry.Teichmuller.SourceCompactFundamentalDomain
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBasePointIntegral

/-!
# The actual base source formula from the mixed scalar line producer

The original compact cover supplies a genuine compact region for the
scalar analytic formula. Its completed native four-direction integral
transfers to every given genuine region. The resulting base identity
uses the proved mixed line producer, with its explicit classical
commutator and original coefficient variation hypotheses.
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

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "C4" => nativeWeilPeterssonLoweredContraction
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "c" => (12 / (Real.pi : ℂ) ^ 5)

/-- The unchanged base lowered contraction has the original full source
integral on every genuine region. The actual scalar analytic producer is
used on a compact region supplied by the original surface itself. -/
theorem nativeWeilPeterssonBaseLoweredContraction_eq_sourceFour_of_mixed_variation
    (hWP : Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth)
    (hvariation : Unproved.Teichmuller.WeilPeterssonHarmonicIntegralFirstVariation
      R hp hg hgenus hΓ hfree hsmooth)
    (hjets : Unproved.Teichmuller.CanonicalHarmonicEichlerJets.{0})
    (hcomm : LowDimensionalTopology.Unproved.Quasiconformal.ConformalCauchyCommutatorDifferentiation)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ (zeroCoefficient Γ)).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F) (u v w s : E) :
    C4 u v w s 0 = c * (∫ ζ in F, ∫ z : ℍ,
      SourceKernel.four (μ (zeroCoefficient Γ) P₀ F hF₀ u)
        (μ (zeroCoefficient Γ) P₀ F hF₀ v) (μ (zeroCoefficient Γ) P₀ F hF₀ w)
        (μ (zeroCoefficient Γ) P₀ F hF₀ s) ζ z ∂flatArea ∂flatArea) := by
  obtain ⟨F', hF', hcompact⟩ := exists_sourceCompactHalfPlaneFundamentalRegion R hΓ hp
  let P := sourceHalfPlaneFuchsianGroup hΓ
  have hregion : Fuchsian.IsHalfPlaneFundamentalRegion P F' := hF'
  have hF₀' : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F' :=
    halfPlaneRegion_of_group_eq (deformedGroup_zeroCoefficient_projective hΓ) P₀ P hregion
  have hbase := nativeWeilPeterssonBaseLoweredContraction_eq_sourceFour_of_line_identity
    R hp hg hgenus hΓ hfree hsmooth hWP hvariation hjets P₀ F' hF₀'
    (fun j k x => nativeWeilPeterssonLocalCoefficient_line_mixed_source_integral
      R hp hg hgenus hΓ hfree hsmooth hWP hcomm P F' hregion hcompact P₀ hF₀' j k x)
    u v w s
  have heq := nativeWeilPeterssonSourceFour_integral_eq_of_regions
    R hp hg hgenus hΓ hfree hsmooth (zeroCoefficient Γ) P₀ F F' hF₀ hF₀' u v w s
  exact hbase.trans (congrArg (fun z : ℂ => c * z) heq.symm)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
