module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscHarmonicProjectionCovariance
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyRightTranslation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyHarmonicProjection
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedNativeTarget

/-! # The projected source direction is the same actual native harmonic transport

The same normalization automorphism transports the literal source projector
of RnmD to the native harmonic projection of the original gammaDerivative.
The original coefficient, direction, and deformed reference are retained.
This statement does not compare integration domains.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson

variable {Γ : Subgroup Deck}

/-- The exact normalization phase commutes with the source projector at
every disc point for the same actual transported compatible direction. -/
theorem harmonicProjD_RnmD_cayley_normalization
    (hΓ : IsFuchsian Γ) (ν : Ball Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    (A : ℂ → ℂ) (hA : IsConformalOnto A unitDisc unitDisc)
    (hWA : ∀ z ∈ unitDisc, TakhtajanTeo.wD κ z = A (nativeCayleyMap ν z))
    (μ : Space Γ) {z : ℂ} (hz : z ∈ unitDisc) :
    TakhtajanTeo.harmonicProjD (TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ) (A z) *
        (conj (deriv A z) / deriv A z) =
      TakhtajanTeo.harmonicProjD (cayleyBeltrami (gammaDerivative hΓ ν μ).val) z :=
  TakhtajanTeo.harmonicProjD_conformal_covariance_ae hA
    (RnmD_cayleyBeltrami_normalization_ae hΓ ν κ hκae A hA hWA μ) hz

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "pY" => deformedTargetCover R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν

/-- The source projected direction, with its actual normalization phase,
is the harmonic transport on the same genuine deformed reference. -/
theorem harmonicProjD_RnmD_eq_nativeHarmonicTransport_ae
    (κ : ℂ → ℂ) (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    (A : ℂ → ℂ) (hA : IsConformalOnto A unitDisc unitDisc)
    (hWA : ∀ z ∈ unitDisc, TakhtajanTeo.wD κ z = A (nativeCayleyMap ν z))
    (μ : Space Γ) :
    (fun z => TakhtajanTeo.harmonicProjD (TakhtajanTeo.RnmD (cayleyBeltrami μ.val) κ) (A z) *
        (conj (deriv A z) / deriv A z)) =ᵐ[volume.restrict unitDisc]
      cayleyBeltrami (NativePetersson.harmonicProjection Y P pY hpY F hF
        (gammaDerivative hΓ ν μ)).val := by
  filter_upwards [NativePetersson.harmonicProjD_cayleyBeltrami_eq_harmonicProjection_ae
    Y P pY hpY F hF (deformedGroup_spec hΓ ν).1 (gammaDerivative hΓ ν μ),
    ae_restrict_mem isOpen_ball.measurableSet] with z hz hzD
  exact (harmonicProjD_RnmD_cayley_normalization hΓ ν κ hκae A hA hWA μ hzD).trans hz

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
