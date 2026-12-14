module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceDirectionRecenter
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPSourceRegionTransfer
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernelAE

/-!
# The full original source integral under the actual reference change

The actual derivative identifies the four harmonic coefficient classes.
The principal-value and ordinary kernels respect those classes. Equality
of the genuine projective groups and the fundamental-domain integral
theorem then retain both independently chosen original regions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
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
local notation "hP" => canonicalHandleGroupPresentation g
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "μR" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

variable (ν μ : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "μY" => nativeWeilPeterssonSourceDirection Y hpY hg hY hΔ hfY hsmooth
local notation "κ" => translatedBall hΓ ν μ
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "J" => fderiv ℝ f (BC (β μ.val))

/-- The unchanged full source kernel is carried by the actual reference
derivative, with the two genuine coefficient-region choices retained. -/
theorem nativeWeilPeterssonSourceFour_deformedReference
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ μ).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P' : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΔ κ).map Hyperbolic.realSLMobius))
    (F' : Set ℍ) (hF' : Fuchsian.IsHalfPlaneFundamentalRegion P' F')
    (u v w s : E) (ζ z : ℍ) :
    SourceKernel.four (μY κ P' F' hF' (J u)) (μY κ P' F' hF' (J v))
        (μY κ P' F' hF' (J w)) (μY κ P' F' hF' (J s)) ζ z =
      SourceKernel.four (μR μ P F hF u) (μR μ P F hF v)
        (μR μ P F hF w) (μR μ P F hF s) ζ z := by
  apply SourceKernel.four_eq_of_aeEq
  · exact nativeWeilPeterssonSourceDirection_deformedReference_ae
      R hp hg hgenus hΓ hfree hsmooth ν μ P F hF P' F' hF' u
  · exact nativeWeilPeterssonSourceDirection_deformedReference_ae
      R hp hg hgenus hΓ hfree hsmooth ν μ P F hF P' F' hF' v
  · exact nativeWeilPeterssonSourceDirection_deformedReference_ae
      R hp hg hgenus hΓ hfree hsmooth ν μ P F hF P' F' hF' w
  · exact nativeWeilPeterssonSourceDirection_deformedReference_ae
      R hp hg hgenus hΓ hfree hsmooth ν μ P F hF P' F' hF' s

/-- The full native source integral has the same value in the recentered
surface for any genuine original and target fundamental regions. -/
theorem nativeWeilPeterssonSourceFour_integral_deformedReference
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ μ).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P' : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΔ κ).map Hyperbolic.realSLMobius))
    (F' : Set ℍ) (hF' : Fuchsian.IsHalfPlaneFundamentalRegion P' F')
    (u v w s : E) :
    (∫ ζ in F', ∫ z : ℍ,
      SourceKernel.four (μY κ P' F' hF' (J u)) (μY κ P' F' hF' (J v))
        (μY κ P' F' hF' (J w)) (μY κ P' F' hF' (J s)) ζ z ∂flatArea ∂flatArea) =
      ∫ ζ in F, ∫ z : ℍ,
        SourceKernel.four (μR μ P F hF u) (μR μ P F hF v)
          (μR μ P F hF w) (μR μ P F hF s) ζ z ∂flatArea ∂flatArea := by
  have hF₀ : Fuchsian.IsHalfPlaneFundamentalRegion P F' :=
    halfPlaneRegion_of_group_eq
      (deformedGroup_translatedBall_projectiveImage hΓ ν μ).symm P P' hF'
  calc
    _ = ∫ ζ in F', ∫ z : ℍ,
        SourceKernel.four (μR μ P F' hF₀ u) (μR μ P F' hF₀ v)
          (μR μ P F' hF₀ w) (μR μ P F' hF₀ s) ζ z ∂flatArea ∂flatArea := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ζ => integral_congr_ae
        (Eventually.of_forall fun z => nativeWeilPeterssonSourceFour_deformedReference
          R hp hg hgenus hΓ hfree hsmooth ν μ P F' hF₀ P' F' hF' u v w s ζ z)
    _ = _ := (nativeWeilPeterssonSourceFour_integral_eq_of_regions
      R hp hg hgenus hΓ hfree hsmooth μ P F F' hF hF₀ u v w s).symm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
