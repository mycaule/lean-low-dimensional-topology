module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonBilinearForm
public import LowDimensionalTopology.Geometry.Teichmuller.NativeRealTangentTrivialization
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFormInterior
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothTwoFormCoordinates

/-! # The WP fundamental form in real coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)

local notation "E" => Fin (3*g-3) → ℂ
local notation "TI" => 𝓘(ℂ, E)
local notation "RI" => 𝓘(ℝ, E)
local notation "C" => canonicalComplexChartedSpace R hg hgenus hΓ hfree hp
local notation "coord" => nativeWeilPeterssonCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree
local notation "realify" => nativeRealComplexTangentEquiv R hp hg hgenus hΓ hfree
local notation "realCoord" =>
  nativeWeilPeterssonRealTangentCoordinateEquiv R hp hg hgenus hΓ hfree
local notation "originalForm" =>
  nativeWeilPeterssonFundamentalForm R hp hg hgenus hΓ hfree
local notation "realManifold" =>
  Topology.IsOpenEmbedding.isManifold_singleton (I := RI) (n := ω)
    (canonicalBersCoordinates_isOpenEmbedding R hg hgenus hΓ hfree hp)

/-- The same original WP fundamental form on the actual real tangent fibre. -/
def nativeWeilPeterssonRealFundamentalForm (q : TeichmullerSpace.{0,0} R) :
    letI := C
    TangentSpace RI q [⋀^Fin 2]→L[ℝ] ℝ := by
  let := C
  exact (originalForm q).compContinuousLinearMap (realify q).toContinuousLinearMap

local notation "realForm" =>
  nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree

/-- Every value is exactly the original form pulled back by same-point
realification, without changing its first-linear convention or factor. -/
@[simp] theorem nativeWeilPeterssonRealFundamentalForm_apply
    (q : TeichmullerSpace.{0,0} R) :
    letI := C
    ∀ v : Fin 2 → TangentSpace RI q,
      realForm q v = originalForm q (fun i => realify q (v i)) := by
  let := C
  exact fun _ => rfl

/-- Actual inverse real tangent coordinates agree with the original inverse
complex coordinates after the same-point identification. -/
theorem nativeWeilPeterssonRealFundamentalForm_inverse_coordinates
    (q : TeichmullerSpace.{0,0} R) (v w : E) :
    letI := C
    realForm q ![(realCoord q).symm v, (realCoord q).symm w] =
      originalForm q ![(coord q).symm v, (coord q).symm w] := by
  let := C
  rw [nativeWeilPeterssonRealFundamentalForm_apply]
  exact congrArg (originalForm q) (by
    funext i
    fin_cases i <;> rfl)

/-- The entire actual two-form in the actual inverse real Bers coordinates. -/
def nativeWeilPeterssonFundamentalRealCoordinateForm
    (a : TeichmullerSpace.{0,0} R) (t : E) : E [⋀^Fin 2]→L[ℝ] ℝ := by
  let := C
  let q := (chart a).symm t
  exact (realForm q).compContinuousLinearMap (realCoord q).symm.toContinuousLinearMap

local notation "coordinateForm" =>
  nativeWeilPeterssonFundamentalRealCoordinateForm R hp hg hgenus hΓ hfree

/-- Its evaluations are evaluations on the actual inverse real tangent frame. -/
@[simp] theorem nativeWeilPeterssonFundamentalRealCoordinateForm_apply
    (a : TeichmullerSpace.{0,0} R) (t v w : E) :
    letI := C
    coordinateForm a t ![v, w] =
      realForm ((chart a).symm t)
        ![(realCoord ((chart a).symm t)).symm v,
          (realCoord ((chart a).symm t)).symm w] := by
  let := C
  change realForm ((chart a).symm t)
      (fun i => (realCoord ((chart a).symm t)).symm (![v, w] i)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The genuine tangent inverse trivialization gives precisely these coordinates. -/
theorem nativeWeilPeterssonRealFundamentalForm_coordinates
    (a q : TeichmullerSpace.{0,0} R) :
    letI := C
    letI : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
    (realForm q).compContinuousLinearMap
        ((trivializationAt E (TangentSpace RI) a).symmL ℝ q) =
      coordinateForm a ((chart a) q) := by
  let := C
  let : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
  rw [nativeWeilPeterssonRealTangentCoordinateEquiv_symmL]
  change (realForm q).compContinuousLinearMap (realCoord q).symm.toContinuousLinearMap =
    (realForm ((chart a).symm ((chart a) q))).compContinuousLinearMap
      (realCoord ((chart a).symm ((chart a) q))).symm.toContinuousLinearMap
  rw [(chart a).left_inv (show q ∈ (chart a).source from mem_chart_source E q)]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
