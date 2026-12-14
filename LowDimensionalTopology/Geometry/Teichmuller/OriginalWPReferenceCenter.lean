module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceFourRecenter
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBasePointIntegral

/-!
# The actual source integral at the recentered origin

The genuine coefficient translation sends its centre to the actual zero
coefficient. Thus the established source integral transport specializes
to the original harmonic base point on the actual deformed surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open GammaMeasurableBeltrami

/-- The actual translated ball coefficient at its centre is the genuine
zero coefficient in the actual normalized target group. -/
theorem translatedBall_self_eq_zeroCoefficient
    {Γ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ) :
    translatedBall hΓ ν ν = TeichmullerSpace.zeroCoefficient (deformedGroup hΓ ν) := by
  apply Subtype.ext
  apply Subtype.ext
  exact translation_base ν

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0}) (ν : Ball Γ)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "μR" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "μY" => nativeWeilPeterssonSourceDirection Y hpY hg hY hΔ hfY hsmooth
local notation "ν₀" => zeroCoefficient Δ
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "J" => fderiv ℝ f (BC (β ν.val))

/-- The full source integral at an arbitrary original coefficient equals
the full source integral at the actual recentered zero coefficient,
with the original coordinate directions carried by the actual derivative. -/
theorem nativeWeilPeterssonSourceFour_integral_deformedReference_center
    (P : Fuchsian.HalfPlaneFuchsianGroup ((Δ).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P₀ : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΔ ν₀).map Hyperbolic.realSLMobius))
    (F₀ : Set ℍ) (hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P₀ F₀)
    (u v w s : E) :
    (∫ ζ in F₀, ∫ z : ℍ,
      SourceKernel.four (μY ν₀ P₀ F₀ hF₀ (J u)) (μY ν₀ P₀ F₀ hF₀ (J v))
        (μY ν₀ P₀ F₀ hF₀ (J w)) (μY ν₀ P₀ F₀ hF₀ (J s)) ζ z ∂flatArea ∂flatArea) =
      ∫ ζ in F, ∫ z : ℍ,
        SourceKernel.four (μR ν P F hF u) (μR ν P F hF v)
          (μR ν P F hF w) (μR ν P F hF s) ζ z ∂flatArea ∂flatArea := by
  have h := nativeWeilPeterssonSourceFour_integral_deformedReference
    R hp hg hgenus hΓ hfree hsmooth ν ν P F hF
  rw [translatedBall_self_eq_zeroCoefficient hΓ ν] at h
  exact h P₀ F₀ hF₀ u v w s

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
