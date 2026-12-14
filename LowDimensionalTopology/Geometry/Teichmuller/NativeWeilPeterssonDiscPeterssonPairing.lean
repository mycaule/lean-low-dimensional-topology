module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicDiscInvariance
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscCofinite
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscHarmonicDirections

/-! # The source chosen-domain pairing of the original moving WP frame

Both the source's chosen domain and the actual inverse-coordinate tangent
directions are identified. The same deformed group, pointwise harmonic
coefficients and first-linear slots are retained at every original point.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces WeilPetersson Hyperbolic

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius)) (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hΓ : LiZhongQC.IsFuchsian Γ) (F : Set ℍ)
    (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

include hp hΓ hF in
/-- The unchanged source first-linear Petersson pairing, on its actual
chosen domain, equals the original pairing on the original genuine region. -/
theorem innerGamma_cayley_coefficient_eq_pairing
    (q r : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    TakhtajanTeo.innerGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami (coefficient R p q)) (cayleyBeltrami (coefficient R p r)) =
      beltramiPairing F (coefficient R p q) (coefficient R p r) := by
  rw [TakhtajanTeo.innerGamma_eq_integral
    (DiskPoincare.liftedDiscGroup_sourceFuchsian Γ hΓ)
    (DiskPoincare.cayleyRegion_sourceFundDomain P F hF)
    (isGammaInvD_cayleyBeltrami_coefficient R p hp q)
    (isGammaInvD_cayleyBeltrami_coefficient R p hp r),
    beltramiPairing_eq_cayley_integral F hF.1.measurableSet]
  apply setIntegral_congr_fun (cayleyRegion_measurable F hF.1.measurableSet)
  intro z _
  dsimp only [TakhtajanTeo.rho]
  rw [discAreaDensity_formula]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport Hyperbolic WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "β" => coefficientProjection R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth
local notation "μD" => nativeWeilPeterssonDiscSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "Q" => nativeWeilPeterssonSourceQuadratic R hp hg hgenus hΓ hfree hsmooth
local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "pY" => deformedTargetCover R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp

/-- Each actual moving source direction is pointwise invariant under the
full source matrix group of that same deformed uniformization. -/
theorem nativeWeilPeterssonDiscSourceDirection_isGammaInvD (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E) :
    TakhtajanTeo.IsGammaInvD (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν))
      (μD ν P F hF v) :=
  NativeHarmonicBeltrami.isGammaInvD_cayleyBeltrami_coefficient
    (Y ν) (pY ν) (hpY ν) (Q ν P F hF v)

/-- The actual original local coefficients are the source's literal
chosen-domain pairing of the same inverse-Bers moving tangent frame. -/
theorem nativeWeilPeterssonLocalCoefficient_eq_innerGamma
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (j k : Fin (3 * g - 3)) :
    coeff a j k ((chart a) (β ν.val)) =
      TakhtajanTeo.innerGamma (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν))
        (μD ν P F hF (Pi.single j 1)) (μD ν P F hF (Pi.single k 1)) := by
  rw [nativeWeilPeterssonLocalCoefficient_disc_harmonic_integral
    R hp hg hgenus hΓ hfree hsmooth a ν P F hF j k,
    TakhtajanTeo.innerGamma_eq_integral
      (DiskPoincare.liftedDiscGroup_sourceFuchsian (deformedGroup hΓ ν)
        (deformedGroup_spec hΓ ν).1)
      (DiskPoincare.cayleyRegion_sourceFundDomain P F hF)
      (nativeWeilPeterssonDiscSourceDirection_isGammaInvD
        R hp hg hgenus hΓ hfree hsmooth ν P F hF (Pi.single j 1))
      (nativeWeilPeterssonDiscSourceDirection_isGammaInvD
        R hp hg hgenus hΓ hfree hsmooth ν P F hF (Pi.single k 1))]
  apply setIntegral_congr_fun (cayleyRegion_measurable F hF.1.measurableSet)
  intro z _
  dsimp only [TakhtajanTeo.rho]
  rw [discAreaDensity_formula]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
