module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceRegionTransfer
public import LowDimensionalTopology.Geometry.Teichmuller.SourceCompactFundamentalDomain

/-!
# Compact original regions for the same native source integral

The original compact uniformizing cover supplies a compact region for the
actual deformed group. The full source integral transfers from that region
to every independently given genuine region, retaining its coefficient
directions and its original normalization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

include R hp hgenus in
/-- The actual normalized target group admits a genuine source region with
compact closure in the unchanged half-plane. -/
theorem exists_nativeWeilPeterssonCompactSourceRegion
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius)) :
    ∃ F₀ : Set ℍ, Fuchsian.IsHalfPlaneFundamentalRegion P F₀ ∧
      IsCompact (closure F₀) := by
  obtain ⟨F₀, hF₀, hcompact⟩ := exists_sourceCompactHalfPlaneFundamentalRegion
    (deformedNativeSurface R hgenus hΓ hp ν) (deformedGroup_spec hΓ ν).1
    (deformedNativeSurface_uniformization R hgenus hΓ hp ν)
  exact ⟨F₀, halfPlaneRegion_of_same_group P _ hF₀, hcompact⟩

/-- The same full native source integral on an arbitrary genuine region is
its integral on an actual compact region supplied by the original cover. -/
theorem nativeWeilPeterssonSourceFour_integral_eq_compactRegion
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    ∃ (F₀ : Set ℍ) (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P F₀),
      IsCompact (closure F₀) ∧ ∀ u v w s : E,
        (∫ ζ in F, ∫ z : ℍ,
          SourceKernel.four (μ ν P F hF u) (μ ν P F hF v)
            (μ ν P F hF w) (μ ν P F hF s) ζ z ∂flatArea ∂flatArea) =
          ∫ ζ in F₀, ∫ z : ℍ,
            SourceKernel.four (μ ν P F₀ hF₀ u) (μ ν P F₀ hF₀ v)
              (μ ν P F₀ hF₀ w) (μ ν P F₀ hF₀ s) ζ z ∂flatArea ∂flatArea := by
  obtain ⟨F₀, hF₀, hcompact⟩ := exists_nativeWeilPeterssonCompactSourceRegion R hp hgenus hΓ ν P
  exact ⟨F₀, hF₀, hcompact, fun u v w s =>
    nativeWeilPeterssonSourceFour_integral_eq_of_regions
      R hp hg hgenus hΓ hfree hsmooth ν P F F₀ hF hF₀ u v w s⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
