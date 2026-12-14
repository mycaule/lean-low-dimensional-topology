module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaMarkingBersDerivative
public import LowDimensionalTopology.Geometry.Teichmuller.GammaWeilPeterssonRealTangentForm

/-!
# The original real tangent form on genuine coefficient derivatives

The same original tangent form evaluates actual nonzero coefficient
derivatives by their literal transported harmonic pairing. The original
twice-real-part convention and the retained smoothing input are unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami BersWeighted NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "RI" => 𝓘(ℝ, E)
local notation "TI" => 𝓘(ℂ, E)
local notation "TG" => LiZhongQC.TeichGamma Γ
local notation "hfree" => closedUniformization_deckActsFreely R hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "mΓ" => gammaQCMetricSpace R hg hgenus hΓ hfree hp
local notation "CG" => gammaBersChartedSpace R hg hgenus hΓ hfree hp
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "D" => canonicalGammaDiffeomorph R hp hg hgenus hΓ hfree hsmooth
local notation "W" => weightedLinearBersCoordinates R hg hgenus hP hΓ hp
local notation "coord" => gammaWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ
local notation "complexCoord" => gammaWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ
local notation "realify" => gammaRealComplexTangentEquiv R hp hg hgenus hΓ
local notation "T" => gammaWeilPeterssonTangentHarmonicEquiv R hp hg hgenus hΓ hsmooth

/-- The original real tangent form has its literal native integral whenever
the two actual tangent coordinates are the displayed genuine derivatives. -/
theorem gammaWeilPeterssonRealTangentForm_nonzeroDerivative
    (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map Hyperbolic.realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    letI := C; letI := mΓ; letI := CG
    ∀ (a : TG) (v w : TangentSpace RI a) (δ η : GammaMeasurableBeltrami.Space Γ),
      Quotient.mk _ (toSourceGamma ν) = a →
      coord a v = W (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) →
      coord a w = W (nonzeroBersDerivative R hp hg hgenus hΓ ν η) →
      gammaWeilPeterssonRealTangentForm R hp hg hgenus hΓ hsmooth a v w =
        2 * (WeilPetersson.beltramiPairing F
          (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
            (deformedTargetCover R hgenus hΓ hp ν)
            (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
            (gammaDerivative hΓ ν δ)).val
          (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
            (deformedTargetCover R hgenus hΓ hp ν)
            (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
            (gammaDerivative hΓ ν η)).val).re := by
  let := C; let := mΓ; let := CG
  intro a v w δ η hpoint hv hw
  have ha : D (β ν.val) = a :=
    (canonicalGammaDiffeomorph_projection R hp hg hgenus hΓ hfree hsmooth ν).trans hpoint
  cases ha
  have hT (u : TangentSpace RI (D (β ν.val))) (ξ : GammaMeasurableBeltrami.Space Γ)
      (hu : coord (D (β ν.val)) u = W (nonzeroBersDerivative R hp hg hgenus hΓ ν ξ)) :
      (T ν P F hF (realify (D (β ν.val)) u)).val.val =
        (NativePetersson.harmonicProjection (deformedNativeSurface R hgenus hΓ hp ν) P
          (deformedTargetCover R hgenus hΓ hp ν)
          (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
          (gammaDerivative hΓ ν ξ)).val := by
    have hcu : complexCoord (D (β ν.val)) (realify (D (β ν.val)) u) =
        W (nonzeroBersDerivative R hp hg hgenus hΓ ν ξ) := hu
    rw [gammaWeilPeterssonTangentHarmonicEquiv_val_eq_ahlforsWeill, hcu,
      ContinuousLinearEquiv.symm_apply_apply]
    have hc := congrArg
      (fun L : GammaMeasurableBeltrami.Space Γ →L[ℂ]
        Automorphic (deformedGroup hΓ ν) => L ξ)
      (nonzeroBersDerivative_commutation R hp hg hgenus hΓ ν)
    change (inverseBersDerivativeEquiv R hp hg hgenus hΓ ν).symm
        (nonzeroBersDerivative R hp hg hgenus hΓ ν ξ) =
      automorphicIntegralOperator (deformedGroup_spec hΓ ν).1 (gammaDerivative hΓ ν ξ) at hc
    rw [hc]
    exact congrArg Subtype.val
      (NativePetersson.harmonicProjection_eq_ahlforsWeill_integral
        (deformedNativeSurface R hgenus hΓ hp ν) P
        (deformedTargetCover R hgenus hΓ hp ν)
        (deformedNativeSurface_uniformization R hgenus hΓ hp ν) F hF
        (deformedGroup_spec hΓ ν).1 (gammaDerivative hΓ ν ξ)).symm
  rw [gammaWeilPeterssonRealTangentForm_apply,
    gammaWeilPeterssonCore_integral R hp hg hgenus hΓ hsmooth ν P F hF,
    hT v δ hv, hT w η hw]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
