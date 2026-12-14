module

public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceHarmonicAmbient
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceWeilPeterssonCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSourceKernels

/-!
# Original source directions under the actual reference change

The coordinate derivative of the normalized reference map and its harmonic
ambient-class identity identify the same source directions almost everywhere.
Both genuine region choices are retained; no pointwise regularity of chosen
representatives or curvature transport is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "μR" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth

variable (ν μ : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "CY" => canonicalComplexChartedSpace Y hg hY hP hΔ hfY hpY hsmooth
local notation "βY" => coefficientProjection Y hg hY hP hΔ hfY hpY
local notation "WY" => weightedLinearBersCoordinates Y hg hY hP hΔ hpY
local notation "KY" => nativeWeilPeterssonCoordinateEquiv Y hpY hg hY hΔ hfY hsmooth
local notation "μY" => nativeWeilPeterssonSourceDirection Y hpY hg hY hΔ hfY hsmooth
local notation "κ" => translatedBall hΓ ν μ
local notation "A" => deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν

/-- The actual reference-coordinate derivative carries the original chosen
source direction to the same almost-everywhere class on the unchanged
half-plane, for every genuine source and target region. -/
theorem nativeWeilPeterssonSourceDirection_deformedReference_ae
    (P : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΓ μ).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (P' : Fuchsian.HalfPlaneFuchsianGroup
      ((deformedGroup hΔ κ).map Hyperbolic.realSLMobius))
    (F' : Set ℍ) (hF' : Fuchsian.IsHalfPlaneFundamentalRegion P' F') (u : E) :
    μY κ P' F' hF' (fderiv ℝ f (BC (β μ.val)) u) =ᵐ[WeilPetersson.flatArea]
      μR μ P F hF u := by
  let := C
  let := CY
  let v := (K (β μ.val)).symm u
  let w := mfderiv TI TI A (β μ.val) v
  have hpoint : A (β μ.val) = βY (κ).val := by
    rw [coefficientProjection_ball R hg hgenus hΓ hfree hp μ,
      coefficientProjection_ball Y hg hY hΔ hfY hpY κ]
    exact deformedReferenceChangeEquiv_coefficientProjection
      R hp hg hgenus hΓ hfree ν μ
  have hJ : KY (A (β μ.val)) w = fderiv ℝ f (BC (β μ.val)) u := by
    simpa only [w, v, ContinuousLinearEquiv.apply_symm_apply] using
      deformedReferenceWeilPeterssonCoordinateMap_tangent
        R hp hg hgenus hΓ hfree hsmooth ν (β μ.val) v
  have hKY : KY (βY (κ).val)
      (tangentSpaceCast TI (A (β μ.val)) (βY (κ).val) w) = KY (A (β μ.val)) w := by
    have h := canonicalBersTangentEquiv_pointEq Y hpY hg hY hΔ hfY hsmooth hpoint w
    rw [canonicalTangentEquivOfPointEq_eq_tangentSpaceCast] at h
    exact congrArg WY h
  have ht : (KY (βY (κ).val)).symm (fderiv ℝ f (BC (β μ.val)) u) =
      tangentSpaceCast TI (A (β μ.val)) (βY (κ).val) w := by
    apply (KY (βY (κ).val)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hJ.symm.trans hKY.symm
  have hamb :
      (nonzeroTangentHarmonicEquiv Y hpY hg hY hΔ hfY κ P' F' hF' hsmooth
        (tangentSpaceCast TI (A (β μ.val)) (βY (κ).val) w)).val.val =
      (nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree μ P F hF hsmooth v).val.val := by
    exact deformedReferenceChangeEquiv_harmonic_ambient
      R hp hg hgenus hΓ hfree hsmooth ν μ P F hF P' F' hF' v
  apply ae_hyperbolic_iff.mp
  change (fun z : ℍ => (nonzeroTangentHarmonicEquiv Y hpY hg hY hΔ hfY
    κ P' F' hF' hsmooth ((KY (βY (κ).val)).symm (fderiv ℝ f (BC (β μ.val)) u))).val.val z)
      =ᵐ[volume] fun z : ℍ =>
        (nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree μ P F hF hsmooth v).val.val z
  rw [ht]
  exact Filter.Eventually.of_forall fun z => congrArg (fun b : Ambient => b z) hamb

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
