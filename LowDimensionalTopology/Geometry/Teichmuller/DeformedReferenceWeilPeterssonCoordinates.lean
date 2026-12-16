module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonReferenceCoordinates
import all LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonReferenceCoordinates

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonSmoothForm
public import LowDimensionalTopology.Geometry.Teichmuller.DeformedReferenceWeilPeterssonNaturality
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBaseCoordinateClosedness
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Actual finite Bers coordinates for the WP reference pullback

Both coordinate maps use the original normalized translation and its actual
analytic inverse on the full open Bers images. The local coordinate tensor
identity follows from the actual harmonic-naturalness consumer. Differentiability
at the deformed origin is transported from the fixed original surface only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "β" => coefficientProjection R hg hgenus hΓ hfree hp
local notation "BC" => bersCoordinates R hg hgenus hΓ hfree hp
local notation "W" => weightedLinearBersCoordinates R hg hgenus hΓ hp
local notation "K" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))
local notation "Ω" => nativeWeilPeterssonFundamentalRealCoordinateForm
  R hp hg hgenus hΓ hfree (basePoint R)

variable (ν : Ball Γ)
local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "Δ" => deformedGroup hΓ ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "CY" => canonicalComplexChartedSpace Y hg hY hΔ hfY hpY
local notation "BCY" => bersCoordinates Y hg hY hΔ hfY hpY
local notation "WY" => weightedLinearBersCoordinates Y hg hY hΔ hpY
local notation "KY" => nativeWeilPeterssonCoordinateEquiv Y hpY hg hY hΔ hfY
local notation "chartY" => nativeWeilPeterssonCoordinateChart Y hpY hg hY hΔ hfY
local notation "UY" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chartY (basePoint Y))))
local notation "ΩY" => nativeWeilPeterssonFundamentalRealCoordinateForm
  Y hpY hg hY hΔ hfY (basePoint Y)
local notation "A" => deformedReferenceChangeEquiv R hp hg hgenus hΓ ν

local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "q" => deformedReferenceWeilPeterssonInverseCoordinateMap R hp hg hgenus hΓ ν

include hfree in
/-- The fixed original smoothness theorem, genuine analytic inverse and
local tensor identity imply differentiability of the actual deformed form at 0. -/
theorem differentiableAt_deformedWeilPeterssonCoordinateForm_zero
    : DifferentiableAt ℝ ΩY 0 := by
  obtain ⟨V, hVo, hν, _, hV⟩ := nativeWeilPeterssonCoordinateForm_deformedReference_local_pullback
    R hp hg hgenus hΓ hfree ν
  have ha := deformedReferenceWeilPeterssonCoordinateMap_analytic R hp hg hgenus hΓ hfree ν
  obtain ⟨_, hqU, _, hfq⟩ := deformedReferenceWeilPeterssonCoordinateMap_domains
    R hp hg hgenus hΓ hfree ν
  have h0 : (0 : E) ∈ UY := wp_deformed_origin_mem R hp hg hgenus hΓ ν
  have hq0 : q 0 = BC (β ν.val) :=
    deformedReferenceWeilPeterssonInverseCoordinateMap_zero R hp hg hgenus hΓ hfree ν
  have hqc : ContDiffAt ℝ 2 q 0 := (ha.2 0 h0).restrictScalars.contDiffAt
  have hdq := hqc.differentiableAt (by norm_num)
  have hΩ : DifferentiableAt ℝ Ω (q 0) :=
    ((contDiffOn_nativeWeilPeterssonFundamentalRealCoordinateForm_of_localSmoothness
      R hp hg hgenus hΓ hfree (basePoint R)).contDiffAt
        ((chart (basePoint R)).open_target.mem_nhds (hqU h0))).differentiableAt (by simp)
  have hdq' : DifferentiableAt ℝ (fderiv ℝ q) 0 :=
    (hqc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hρ := (hΩ.comp 0 hdq).continuousAlternatingMapCompContinuousLinearMap hdq'
  apply hρ.congr_of_eventuallyEq
  have hV0 : q 0 ∈ V := by rwa [hq0]
  filter_upwards [(chartY (basePoint Y)).open_target.mem_nhds h0,
    hdq.continuousAt.preimage_mem_nhds (hVo.mem_nhds hV0)] with y hy hyV
  have hevent : (fun z => f (q z)) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartY (basePoint Y)).open_target.mem_nhds hy] with z hz
    exact hfq z hz
  have hD : (fderiv ℝ f (q y)).comp (fderiv ℝ q y) = ContinuousLinearMap.id ℝ E := by
    have h := hevent.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_comp y ((ha.1 _ (hqU hy)).differentiableAt.restrictScalars ℝ)
      ((ha.2 _ hy).differentiableAt.restrictScalars ℝ), fderiv_id] at h
    exact h
  simp only [Function.comp_def]
  rw [hV (q y) hyV, hfq y hy]
  apply ContinuousAlternatingMap.ext
  intro v
  change ΩY y v = ΩY y (fun i => fderiv ℝ f (q y) (fderiv ℝ q y (v i)))
  congr 1
  funext i
  exact (congrArg (fun L : E →L[ℝ] E => L (v i)) hD).symm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
