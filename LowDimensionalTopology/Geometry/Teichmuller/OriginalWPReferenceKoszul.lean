module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPReferenceMetricPullback
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulPullback

/-!
# The actual reference map transports the original real Koszul connection

The metric is the original twice-real-part WP metric, the Jacobian is the
actual reference differential, and its inverse is the actual inverse map.
The sole metric regularity input is local coefficient smoothness on the
original surface; the established inverse-reference formula supplies it on
the actual deformed surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff ComplexOrder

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
local notation "hP" => canonicalHandleGroupPresentation g
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))
local notation "M" => nativeWeilPeterssonCoefficientMatrix
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

variable (ν : Ball Γ)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν
local notation "hY" => deformedNativeSurface_hasGenus R hgenus hΓ hp ν
local notation "hΔ" => And.left (deformedGroup_spec hΓ ν)
local notation "hfY" => deformedNativeSurface_actsFreely R hgenus hΓ hp ν
local notation "chartY" => nativeWeilPeterssonCoordinateChart Y hpY hg hY hΔ hfY hsmooth
local notation "UY" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chartY (basePoint Y))))
local notation "MY" => nativeWeilPeterssonCoefficientMatrix
  Y hpY hg hY hΔ hfY hsmooth (basePoint Y)
local notation "f" => deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
local notation "q" => deformedReferenceWeilPeterssonInverseCoordinateMap R hp hg hgenus hΓ ν

/-- All-point connection transformation for the exact original real Koszul
formula. No classical comparison or curvature-naturality input is used. -/
theorem nativeWeilPeterssonDeformedReference_koszul_map
    (hWP : WeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree hsmooth)
    (t : E) (ht : t ∈ U) (u v : E) :
    fderiv ℝ f t (FiniteKahlerCoordinateContract.koszul M t u v) =
      fderiv ℝ (fderiv ℝ f) t u v +
        FiniteKahlerCoordinateContract.koszul MY (f t)
          (fderiv ℝ f t u) (fderiv ℝ f t v) := by
  have hWPY := nativeWeilPeterssonLocalCoefficientSmoothness_deformedReference
    R hp hg hgenus hΓ hfree hsmooth ν hWP
  have hM := contDiffOn_nativeWeilPeterssonClassicalMatrix R hp hg hgenus hΓ hfree hsmooth hWP
  have hMY := contDiffOn_nativeWeilPeterssonClassicalMatrix Y hpY hg hY hΔ hfY hsmooth hWPY
  have hm := FiniteKahlerCoordinateContract.contDiffOn_metricOperator M U hM
  have hmY := FiniteKahlerCoordinateContract.contDiffOn_metricOperator MY UY hMY
  have hfU := (deformedReferenceWeilPeterssonCoordinateMap_domains
    R hp hg hgenus hΓ hfree hsmooth ν).1
  have ha := (deformedReferenceWeilPeterssonCoordinateMap_analytic
    R hp hg hgenus hΓ hfree hsmooth ν).1
  have hJ := (deformedReferenceWeilPeterssonCoordinateMap_inverse_derivatives
    R hp hg hgenus hΓ hfree hsmooth ν t ht).2
  have hsurj : Function.Surjective (fderiv ℝ f t) := by
    intro z
    refine ⟨fderiv ℝ q (f t) z, ?_⟩
    exact congrArg (fun L : E →L[ℝ] E => L z) hJ
  apply FiniteKahlerCoordinateContract.koszul_map M MY f t
    (nativeWeilPeterssonCoefficientMatrix_posDef
      R hp hg hgenus hΓ hfree hsmooth (basePoint R) t).isUnit
    (nativeWeilPeterssonCoefficientMatrix_posDef
      Y hpY hg hY hΔ hfY hsmooth (basePoint Y) (f t)).isUnit
    ((hm.contDiffAt ((chart (basePoint R)).open_target.mem_nhds ht)).differentiableAt (by simp))
    ((hmY.contDiffAt ((chartY (basePoint Y)).open_target.mem_nhds (hfU ht))).differentiableAt
      (by simp))
    (nativeWeilPeterssonCoefficientMatrix_posDef
      Y hpY hg hY hΔ hfY hsmooth (basePoint Y) (f t)).1
    ((ha t ht).restrictScalars.contDiffAt) _ hsurj u v
  filter_upwards [(chart (basePoint R)).open_target.mem_nhds ht] with z hz
  exact nativeWeilPeterssonDeformedReference_metric_pullback
    R hp hg hgenus hΓ hfree hsmooth ν z hz

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
