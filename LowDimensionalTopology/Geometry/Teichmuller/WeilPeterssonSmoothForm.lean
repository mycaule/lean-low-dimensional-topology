module

public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonRealCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonRealForm
public import LowDimensionalTopology.Geometry.Teichmuller.NativeRealTangentTrivialization
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothFormInterior
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothTwoFormCoordinates

/-!
# The original WP fundamental form as a smooth real tangent two-form

The fibre value is precisely the same-point realification pullback of the
original fundamental form, with English normalization `-2 Im h`. Its actual
inverse real Bers coordinates are smooth by the proved coefficient regularity.
The actual alternating tangent bundle then supplies the smooth section.
-/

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

local notation "realForm" =>
  nativeWeilPeterssonRealFundamentalForm R hp hg hgenus hΓ hfree

local notation "coordinateForm" =>
  nativeWeilPeterssonFundamentalRealCoordinateForm R hp hg hgenus hΓ hfree

/-- The actual inverse-real-coordinate evaluation is smooth by the proved
local coefficient regularity of the original tangent form. -/
theorem contDiffOn_nativeWeilPeterssonRealFundamentalForm_inverse_coordinates_of_localSmoothness
    (a : TeichmullerSpace.{0,0} R) (v w : E) :
    letI := C
    ContDiffOn ℝ ∞ (fun t => let q := (chart a).symm t
      realForm q ![(realCoord q).symm v, (realCoord q).symm w]) (chart a).target := by
  let := C
  apply (contDiffOn_nativeWeilPeterssonFundamentalForm_of_localSmoothness
    R hp hg hgenus hΓ hfree a v w).congr
  intro t _
  exact nativeWeilPeterssonRealFundamentalForm_inverse_coordinates
    R hp hg hgenus hΓ hfree ((chart a).symm t) v w

/-- Smoothness holds in the normed space of entire actual coordinate two-forms. -/
theorem contDiffOn_nativeWeilPeterssonFundamentalRealCoordinateForm_of_localSmoothness
    (a : TeichmullerSpace.{0,0} R) :
    ContDiffOn ℝ ∞ (coordinateForm a) (chart a).target := by
  let := C
  apply FormInterior.contDiffOn_twoForm_of_evaluations
  intro v w
  apply (contDiffOn_nativeWeilPeterssonRealFundamentalForm_inverse_coordinates_of_localSmoothness
    R hp hg hgenus hΓ hfree a v w).congr
  intro t _
  exact nativeWeilPeterssonFundamentalRealCoordinateForm_apply
    R hp hg hgenus hΓ hfree a t v w

/-- The actual alternating tangent bundle section is globally smooth. -/
theorem contMDiff_nativeWeilPeterssonRealFundamentalForm_of_localSmoothness :
    letI := C
    letI : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
    ContMDiff RI (ModelWithCorners.prod RI 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) q (realForm q)) := by
  let := C
  let : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
  intro a
  apply (Bundle.contMDiffAt_section_iff a).mpr
  simp only [FormInterior.form_trivialization]
  have ht : (chart a) a ∈ (chart a).target :=
    (chart a).map_source (mem_chart_source E a)
  have hA := (contDiffOn_nativeWeilPeterssonFundamentalRealCoordinateForm_of_localSmoothness
    R hp hg hgenus hΓ hfree a).contDiffAt ((chart a).open_target.mem_nhds ht)
  have hc : ContMDiffAt RI RI ∞ (chart a) a := by
    change ContMDiffAt RI RI ∞ (extChartAt RI a) a
    exact contMDiffAt_extChartAt
  apply (hA.comp_contMDiffAt hc).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q =>
    nativeWeilPeterssonRealFundamentalForm_coordinates R hp hg hgenus hΓ hfree a q

/-- The original WP fundamental form as an actual smooth real differential form. -/
def nativeWeilPeterssonSmoothFundamentalForm :
    letI := C
    letI : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
    FormInterior.SmoothForm RI (M := TeichmullerSpace.{0,0} R) 2 := by
  let := C
  let : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
  exact ⟨realForm, contMDiff_nativeWeilPeterssonRealFundamentalForm_of_localSmoothness
    R hp hg hgenus hΓ hfree⟩

/-- The bundled smooth form retains exactly the original same-point fibre value. -/
@[simp] theorem nativeWeilPeterssonSmoothFundamentalForm_apply
    (q : TeichmullerSpace.{0,0} R) :
    letI := C
    letI : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
    ∀ v : Fin 2 → TangentSpace RI q,
      nativeWeilPeterssonSmoothFundamentalForm R hp hg hgenus hΓ hfree q v =
        originalForm q (fun i => realify q (v i)) := by
  let := C
  let : IsManifold RI ω (TeichmullerSpace.{0,0} R) := realManifold
  exact nativeWeilPeterssonRealFundamentalForm_apply R hp hg hgenus hΓ hfree q

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
