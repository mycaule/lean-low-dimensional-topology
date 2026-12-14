module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPReferenceKoszul
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerRealCurvaturePullback
public import LowDimensionalTopology.Statements.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality

/-!
# Real curvature under the original WP reference change

The conclusion is the exact registered naturality predicate. The coordinate
curvature is still the original real Koszul commutator, and the differential
and coefficient center are those of the actual reference map. No classical
Kähler comparison or curvature-naturality input is assumed.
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
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))
local notation "M" => nativeWeilPeterssonCoefficientMatrix
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)

section Reference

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

theorem nativeWeilPeterssonDeformedReference_realCurvature_map
    (hWP : WeilPeterssonLocalCoefficientSmoothness R hp hg hgenus hΓ hfree hsmooth)
    (x : E) (hx : x ∈ U) (u v w : E) :
    fderiv ℝ f x (FiniteKahlerCoordinateContract.realCurvature M x u v w) =
      FiniteKahlerCoordinateContract.realCurvature MY (f x)
        (fderiv ℝ f x u) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hWPY := nativeWeilPeterssonLocalCoefficientSmoothness_deformedReference
    R hp hg hgenus hΓ hfree hsmooth ν hWP
  have ha := deformedReferenceWeilPeterssonCoordinateMap_analytic
    R hp hg hgenus hΓ hfree hsmooth ν
  have hmaps := (deformedReferenceWeilPeterssonCoordinateMap_domains
    R hp hg hgenus hΓ hfree hsmooth ν).1
  have hf : ContDiffOn ℝ ∞ f U := fun z hz =>
    (ha.1 z hz).restrictScalars.contDiffAt.contDiffWithinAt
  apply FiniteKahlerCoordinateContract.realCurvature_map M MY f U UY
    (chart (basePoint R)).open_target (chartY (basePoint Y)).open_target
    (contDiffOn_nativeWeilPeterssonClassicalMatrix R hp hg hgenus hΓ hfree hsmooth hWP)
    (contDiffOn_nativeWeilPeterssonClassicalMatrix Y hpY hg hY hΔ hfY hsmooth hWPY)
    (fun z _ => (nativeWeilPeterssonCoefficientMatrix_posDef
      R hp hg hgenus hΓ hfree hsmooth (basePoint R) z).isUnit)
    (fun z _ => (nativeWeilPeterssonCoefficientMatrix_posDef
      Y hpY hg hY hΔ hfY hsmooth (basePoint Y) z).isUnit)
    (fun z _ => (nativeWeilPeterssonCoefficientMatrix_posDef
      Y hpY hg hY hΔ hfY hsmooth (basePoint Y) z).1)
    hf hmaps
    (fun z hz => nativeWeilPeterssonDeformedReference_metric_pullback
      R hp hg hgenus hΓ hfree hsmooth ν z hz) _ x hx u v w
  intro z hz a
  refine ⟨fderiv ℝ q (f z) a, ?_⟩
  exact congrArg (fun L : E →L[ℝ] E => L a)
    (deformedReferenceWeilPeterssonCoordinateMap_inverse_derivatives
      R hp hg hgenus hΓ hfree hsmooth ν z hz).2

end Reference

/-- The exact original registered real-curvature naturality predicate,
proved using its actual metric, Koszul connection, and reference map. -/
theorem nativeWeilPeterssonDeformedReferenceRealCurvatureNaturality :
    LowDimensionalTopology.Unproved.Teichmuller.WeilPeterssonDeformedReferenceRealCurvatureNaturality
      R hp hg hgenus hΓ hfree hsmooth := by
  intro ν
  dsimp only
  intro hWP u v w
  have hx : BC (β ν.val) ∈ U := by
    rw [nativeWeilPeterssonCoordinateChart_target_eq_range]
    exact mem_range_self _
  have h := nativeWeilPeterssonDeformedReference_realCurvature_map
    R hp hg hgenus hΓ hfree hsmooth ν hWP (BC (β ν.val)) hx u v w
  simpa only [deformedReferenceWeilPeterssonCoordinateMap_center] using h

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
