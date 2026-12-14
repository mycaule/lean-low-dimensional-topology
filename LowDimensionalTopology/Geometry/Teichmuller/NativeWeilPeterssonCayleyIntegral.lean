module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing

/-! # The original native WP coordinate coefficients in the disc model -/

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

/-- The original tangent-fibre form is the disc integral of its actual
harmonic representatives on the Cayley image of the same deformed region. -/
theorem nativeWeilPeterssonCore_cayley_integral (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) :
    letI := C
    ∀ v w : TangentSpace TI (β ν.val),
      (core (β ν.val)).inner w v =
        ∫ z in cayleyRegion F, (discAreaDensity z : ℂ) *
          cayleyBeltrami (TH ν P F hF hsmooth v).val.val z *
            conj (cayleyBeltrami (TH ν P F hF hsmooth w).val.val z) := by
  let := C
  intro v w
  exact (nativeWeilPeterssonCore_integral R hp hg hgenus hΓ hfree hsmooth
    ν P F hF v w).trans
      (beltramiPairing_eq_cayley_integral F hF.1.measurableSet _ _)

/-- Every coefficient uses the actual inverse Bers differential at the same
point. Its entire moving frame remains inside the two transported directions. -/
theorem nativeWeilPeterssonLocalCoefficient_cayley_integral
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (j k : Fin (3*g-3)) :
    coeff a j k ((chart a) (β ν.val)) =
      ∫ z in cayleyRegion F, (discAreaDensity z : ℂ) *
        cayleyBeltrami (μ ν P F hF (Pi.single j 1)) z *
          conj (cayleyBeltrami (μ ν P F hF (Pi.single k 1)) z) := by
  let := C
  have hpoint : (chart a).symm ((chart a) (β ν.val)) = β ν.val :=
    (coefficientProjection_eq_chartSymm_at R hg hgenus hΓ hfree hp hsmooth a ν.val).symm
  unfold nativeWeilPeterssonLocalCoefficient
  dsimp only
  rw [hpoint]
  exact nativeWeilPeterssonCore_cayley_integral R hp hg hgenus hΓ hfree hsmooth
    ν P F hF ((K (β ν.val)).symm (Pi.single j 1))
      ((K (β ν.val)).symm (Pi.single k 1))

/-- The same integral gives the actual real metric with its original factor two. -/
theorem nativeWeilPeterssonRealCoordinatePairing_cayley_integral
    (a : TeichmullerSpace.{0,0} R) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F) (v w : E) :
    nativeWeilPeterssonRealCoordinatePairing R hp hg hgenus hΓ hfree hsmooth
        a v w ((chart a) (β ν.val)) =
      2 * (∫ z in cayleyRegion F, (discAreaDensity z : ℂ) *
        cayleyBeltrami (μ ν P F hF v) z *
          conj (cayleyBeltrami (μ ν P F hF w) z)).re := by
  let := C
  have hpoint : (chart a).symm ((chart a) (β ν.val)) = β ν.val :=
    (coefficientProjection_eq_chartSymm_at R hg hgenus hΓ hfree hp hsmooth a ν.val).symm
  unfold nativeWeilPeterssonRealCoordinatePairing
  dsimp only
  rw [hpoint]
  exact congrArg (fun z : ℂ => 2 * z.re)
    (nativeWeilPeterssonCore_cayley_integral R hp hg hgenus hΓ hfree hsmooth
      ν P F hF ((K (β ν.val)).symm v) ((K (β ν.val)).symm w))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
