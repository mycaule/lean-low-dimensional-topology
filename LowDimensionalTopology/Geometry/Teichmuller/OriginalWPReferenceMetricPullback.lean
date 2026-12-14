module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPDeformedReferenceCoefficients
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonOriginalCurvature
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local metric and Jacobian identities for the actual reference map

These are all-point identities on the genuine open Bers target.  In
particular, the metric equality is available as a germ before differentiating
the real Koszul expression.  The inverse is the established actual inverse
reference map, and the metric retains the original factor two.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport
open Unproved.Teichmuller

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
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "H" => nativeWeilPeterssonCore R hp hg hgenus hΓ hfree hsmooth
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree hsmooth
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))
local notation "M" => nativeWeilPeterssonCoefficientMatrix
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "pair" => nativeWeilPeterssonRealCoordinatePairing
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

variable (ν : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "CY" => canonicalComplexChartedSpace Y hg hY hP hΔ hfY hpY hsmooth
local notation "HY" => nativeWeilPeterssonCore Y hpY hg hY hΔ hfY hsmooth
local notation "KY" => nativeWeilPeterssonCoordinateEquiv Y hpY hg hY hΔ hfY hsmooth
local notation "chartY" => nativeWeilPeterssonCoordinateChart Y hpY hg hY hΔ hfY hsmooth
local notation "UY" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chartY (basePoint Y))))
local notation "MY" => nativeWeilPeterssonCoefficientMatrix
  Y hpY hg hY hΔ hfY hsmooth (basePoint Y)
local notation "pairY" => nativeWeilPeterssonRealCoordinatePairing
  Y hpY hg hY hΔ hfY hsmooth (basePoint Y)
local notation "A" => deformedReferenceChangeEquiv R hp hg hgenus hΓ ν
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "q" => deformedReferenceWeilPeterssonInverseCoordinateMap R hp hg hgenus hΓ ν

/-- The original real Koszul metric is the pullback of the actual deformed
one at every point of the true original coordinate domain. -/
theorem nativeWeilPeterssonDeformedReference_metric_pullback
    (t : E) (ht : t ∈ U) (u v : E) :
    FiniteKahlerCoordinateContract.metric M t u v =
      FiniteKahlerCoordinateContract.metric MY (f t)
        (fderiv ℝ f t u) (fderiv ℝ f t v) := by
  let := C
  let := CY
  rw [nativeWeilPeterssonCoordinateChart_target_eq_range] at ht
  obtain ⟨a, rfl⟩ := ht
  have hleft : (chart (basePoint R)).symm (BC a) = a := by
    simpa only [nativeWeilPeterssonCoordinateChart_coe] using
      (chart (basePoint R)).left_inv (mem_chart_source E a)
  have hleftY : (chartY (basePoint Y)).symm (f (BC a)) = A a := by
    rw [deformedReferenceWeilPeterssonCoordinateMap_point]
    simpa only [nativeWeilPeterssonCoordinateChart_coe] using
      (chartY (basePoint Y)).left_inv (mem_chart_source E (A a))
  have hframe (z : E) : mfderiv TI TI A a ((K a).symm z) =
      (KY (A a)).symm (fderiv ℝ f (BC a) z) := by
    apply (KY (A a)).injective
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      deformedReferenceWeilPeterssonCoordinateMap_tangent
        R hp hg hgenus hΓ hfree hsmooth ν a ((K a).symm z)
  have hcore := nativeWeilPeterssonCore_deformedReference_allPoints_pullback
    R hp hg hgenus hΓ hfree hsmooth ν a ((K a).symm u) ((K a).symm v)
  rw [hframe, hframe] at hcore
  have hpair : pair u v (BC a) =
      pairY (fderiv ℝ f (BC a) u) (fderiv ℝ f (BC a) v) (f (BC a)) := by
    dsimp only [nativeWeilPeterssonRealCoordinatePairing]
    rw [hleft, hleftY]
    exact (congrArg (fun z : ℂ => 2 * z.re) hcore).symm
  simpa only [nativeWeilPeterssonClassicalMetric_eq_operator,
    nativeWeilPeterssonRealCoordinateOperator_apply] using hpair

include hfree hsmooth in
/-- The actual reference Jacobian and actual inverse Jacobian are two-sided
inverses throughout the genuine original coordinate domain. -/
theorem deformedReferenceWeilPeterssonCoordinateMap_inverse_derivatives
    (t : E) (ht : t ∈ U) :
    (fderiv ℝ q (f t)).comp (fderiv ℝ f t) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ f t).comp (fderiv ℝ q (f t)) = ContinuousLinearMap.id ℝ E := by
  have ha := deformedReferenceWeilPeterssonCoordinateMap_analytic
    R hp hg hgenus hΓ hfree hsmooth ν
  obtain ⟨hfU, _, hqf, hfq⟩ := deformedReferenceWeilPeterssonCoordinateMap_domains
    R hp hg hgenus hΓ hfree hsmooth ν
  have hleft : (fun z => q (f z)) =ᶠ[𝓝 t] id := by
    filter_upwards [(chart (basePoint R)).open_target.mem_nhds ht] with z hz
    exact hqf z hz
  have hright : (fun z => f (q z)) =ᶠ[𝓝 (f t)] id := by
    filter_upwards [(chartY (basePoint Y)).open_target.mem_nhds (hfU ht)] with z hz
    exact hfq z hz
  constructor
  · have hd := hleft.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_comp t ((ha.2 _ (hfU ht)).differentiableAt.restrictScalars ℝ)
      ((ha.1 _ ht).differentiableAt.restrictScalars ℝ), fderiv_id] at hd
    exact hd
  · have hd := hright.fderiv_eq (𝕜 := ℝ)
    have hdf : DifferentiableAt ℝ f (q (f t)) := by
      simpa only [hqf t ht] using
        (ha.1 t ht).differentiableAt.restrictScalars ℝ
    rw [fderiv_fun_comp (f t)
      hdf
      ((ha.2 _ (hfU ht)).differentiableAt.restrictScalars ℝ), fderiv_id,
      hqf t ht] at hd
    exact hd

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
