module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicCayleyIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonCayleyIntegral
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyIntegrability

/-! # Pointwise disc harmonic representatives of the original moving WP frame -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport NativePetersson
open Hyperbolic WeilPetersson

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "hP" => canonicalHandleGroupPresentation g
local notation "C" => canonicalComplexChartedSpace R hg hgenus hP hΓ hfree hp hsmooth
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "core" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree hsmooth
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth
local notation "μ" => nativeWeilPeterssonSourceDirection R hp hg hgenus hΓ hfree hsmooth
local notation "TH" => nonzeroTangentHarmonicEquiv R hp hg hgenus hΓ hfree
local notation "Y" => deformedNativeSurface R hgenus hΓ hp
local notation "pY" => deformedTargetCover R hgenus hΓ hp
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp

/-- Riesz representation recovers the actual quadratic differential of the
same inverse-coordinate tangent, at the same deformed surface. -/
def nativeWeilPeterssonSourceQuadratic (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E) :
    HolomorphicQuadraticDifferential (Y ν).toRiemannAtlas := by
  letI := C
  let η := TH ν P F hF hsmooth ((K (β ν.val)).symm v)
  exact toQuadratic (Y ν) P (pY ν) (hpY ν) F hF
    (rieszQuadratic (Y ν) P (pY ν) (hpY ν) F hF η.val)

local notation "Q" => nativeWeilPeterssonSourceQuadratic R hp hg hgenus hΓ hfree hsmooth

/-- The arbitrary L-infinity representative and this pointwise harmonic
coefficient agree for flat area, preserving the literal source direction. -/
theorem nativeWeilPeterssonSourceQuadratic_ae (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E) :
    μ ν P F hF v =ᵐ[flatArea]
      NativeHarmonicBeltrami.coefficient (Y ν) (pY ν) (Q ν P F hF v) := by
  let := C
  let η := TH ν P F hF hsmooth ((K (β ν.val)).symm v)
  have hη := (mem_harmonicSubmodule_iff (Y ν) P (pY ν) (hpY ν) F hF η.val).mp η.property
  have hclass : NativeHarmonicBeltrami.ofQuadratic (Y ν) (pY ν) (hpY ν)
      (Q ν P F hF v) = η.val :=
    (harmonicProjection_apply (Y ν) P (pY ν) (hpY ν) F hF η.val).symm.trans hη
  have h := NativeHarmonicBeltrami.ofQuadratic_coe_ae
    (Y ν) (pY ν) (hpY ν) (Q ν P F hF v)
  rw [hclass] at h
  exact ae_hyperbolic_iff.mp h

/-- The exact pointwise disc direction associated to the original tangent. -/
def nativeWeilPeterssonDiscSourceDirection (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E) : ℂ → ℂ :=
  cayleyBeltrami (NativeHarmonicBeltrami.coefficient (Y ν) (pY ν) (Q ν P F hF v))

local notation "μD" => nativeWeilPeterssonDiscSourceDirection R hp hg hgenus hΓ hfree hsmooth

/-- These actual moving directions satisfy the unchanged source hypothesis. -/
theorem nativeWeilPeterssonDiscSourceDirection_isHarmonicD (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v : E) :
    TakhtajanTeo.IsHarmonicD (μD ν P F hF v) :=
  NativeHarmonicBeltrami.isHarmonicD_cayleyBeltrami_coefficient
    (Y ν) (pY ν) (hpY ν) (Q ν P F hF v)

/-- The finite-type norm is taken on the same genuine fundamental region;
the full disc lift is never required to have finite hyperbolic L² norm. -/
theorem nativeWeilPeterssonDiscSourceDirection_pairing_integrable (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v w : E) :
    IntegrableOn (fun z => (discAreaDensity z : ℂ) *
      μD ν P F hF v z * conj (μD ν P F hF w z)) (cayleyRegion F) :=
  NativeHarmonicBeltrami.cayley_coefficient_pairing_integrable
    (Y ν) P (pY ν) (hpY ν) F hF (Q ν P F hF v) (Q ν P F hF w)

/-- The original coefficients are the disc Petersson integral of the actual
pointwise harmonic moving frame, on the Cayley image of the same region. -/
theorem nativeWeilPeterssonLocalCoefficient_disc_harmonic_integral
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (j k : Fin (3*g-3)) :
    coeff a j k ((chart a) (β ν.val)) =
      ∫ z in cayleyRegion F, (discAreaDensity z : ℂ) *
        μD ν P F hF (Pi.single j 1) z * conj (μD ν P F hF (Pi.single k 1) z) := by
  let := C
  have hpoint : (chart a).symm ((chart a) (β ν.val)) = β ν.val :=
    (coefficientProjection_eq_chartSymm_at R hg hgenus hΓ hfree hp hsmooth a ν.val).symm
  have hcoeff : coeff a j k ((chart a) (β ν.val)) =
      beltramiPairing F (μ ν P F hF (Pi.single j 1)) (μ ν P F hF (Pi.single k 1)) := by
    unfold nativeWeilPeterssonLocalCoefficient
    dsimp only
    rw [hpoint]
    exact nativeWeilPeterssonCore_integral R hp hg hgenus hΓ hfree hsmooth ν P F hF
      ((K (β ν.val)).symm (Pi.single j 1)) ((K (β ν.val)).symm (Pi.single k 1))
  refine hcoeff.trans (Eq.trans ?_ (beltramiPairing_eq_cayley_integral F hF.1.measurableSet _ _))
  unfold beltramiPairing weightedPairing
  apply integral_congr_ae
  filter_upwards
    [ae_restrict_of_ae (nativeWeilPeterssonSourceQuadratic_ae R hp hg hgenus hΓ hfree hsmooth
      ν P F hF (Pi.single j 1)),
    ae_restrict_of_ae (nativeWeilPeterssonSourceQuadratic_ae R hp hg hgenus hΓ hfree hsmooth
      ν P F hF (Pi.single k 1))] with z hj hk
  rw [hj, hk]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
