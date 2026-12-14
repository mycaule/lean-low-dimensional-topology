module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleHyperbolicModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalIsometryArea
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.LocalMeasureComparison

/-!
# Finite area of the actual original double

The two supplied original area measures are pushed to their literal sheets.
The constructed double charts retain the actual native quotient density, and
the chart image of a measurable set lies in the union of the two original
half-plane images. Native reflection invariance and the given area patches
therefore dominate the actual quotient measure by this sum. A genuine
countable open cover globalizes the inequality, giving finite whole area
without compactness of S or a separate area certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Pointwise ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩
local instance : MeasurableSpace (BoundaryDouble S (U : Set S)ᶜ) := borel _
local instance : BorelSpace (BoundaryDouble S (U : Set S)ᶜ) := ⟨rfl⟩

/-- The actual sum of the two supplied original area measures, pushed to
their literal sheets in the same double. -/
def OriginalBorderedHyperbolicInput.doubleArea : Measure (BoundaryDouble S (U : Set S)ᶜ) :=
  @Measure.map S (BoundaryDouble S (U : Set S)ᶜ) (borel S) (borel _) (fun s : S =>
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) input.area +
  @Measure.map S (BoundaryDouble S (U : Set S)ᶜ) (borel S) (borel _) (fun s : S =>
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, s) : BoundaryDouble S (U : Set S)ᶜ)) input.area

theorem OriginalBorderedHyperbolicInput.doubleArea_apply
    (B : Set (BoundaryDouble S (U : Set S)ᶜ)) (hB : MeasurableSet B) :
    input.doubleArea B =
      input.area ((fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) ⁻¹' B) +
      input.area ((fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, s) : BoundaryDouble S (U : Set S)ᶜ)) ⁻¹' B) := by
  have hq (b : Bool) : Continuous (fun s : S =>
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)) :=
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  unfold OriginalBorderedHyperbolicInput.doubleArea
  erw [add_apply, Measure.map_apply (hq true).borel_measurable hB,
    Measure.map_apply (hq false).borel_measurable hB]

/-- Actual original charts supply the density formula for the actual double
model, rather than an independently selected area certificate. -/
theorem OriginalBorderedHyperbolicInput.doubleChart_area_neighborhood
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (a : BoundaryDouble S (U : Set S)ᶜ)
    (ha : a ∈ (input.doubleChart e he hne).source) :
    ∃ W : Set (BoundaryDouble S (U : Set S)ᶜ), IsOpen W ∧ a ∈ W ∧
      W ⊆ (input.doubleChart e he hne).source ∧
      ∀ B, MeasurableSet B → B ⊆ W →
        input.doubleHyperbolicModel.areaMeasure B = volume (input.doubleChart e he hne '' B) := by
  apply input.doubleHyperbolicModel.exists_area_chart_neighborhood (input.doubleChart e he hne) a ha
  let := input.doubleMetric
  obtain ⟨r, hr, hdist⟩ := input.doubleChart_locally_isometric e he hne a ha
  refine ⟨Metric.ball a r, Metric.ball_mem_nhds a hr, ?_⟩
  intro x hx y hy
  exact (input.double_model_distance_eq input.doubleHyperbolicModel
    input.doubleHyperbolicModel_halfPlaneCover x y).trans (hdist x hx y hy).symm

/-- The actual quotient area is dominated by the two original supplied sheet
areas. This bound does not need a seam-zero or compact-S assumption. -/
theorem OriginalBorderedHyperbolicInput.doubleModel_area_le_doubleArea :
    input.doubleHyperbolicModel.areaMeasure ≤ input.doubleArea := by
  let M := input.doubleHyperbolicModel
  let : SecondCountableTopology (MobiusDomainQuotient
      (unitDiscMobiusInvariantDomain M.group M.invariant)) := discQuotient_secondCountable M.invariant
  let : SecondCountableTopology (BoundaryDouble S (U : Set S)ᶜ) := M.homeomorph.secondCountableTopology
  apply Auxiliary.Measure.measure_le_of_locally_le
  intro a
  obtain ⟨e, he, hne, ha⟩ := input.doubleChart_cover a
  obtain ⟨W, hWo, haW, hWe, harea⟩ := input.doubleChart_area_neighborhood e he hne a ha
  refine ⟨W, hWo, haW, ?_⟩
  intro B hB hBW
  let q (b : Bool) : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun s => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s)
  have hq (b : Bool) : Continuous (q b) :=
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have hpre (b : Bool) : q b ⁻¹' B ⊆ e.source := by
    intro s hs
    have h := hWe (hBW hs)
    rw [input.doubleChart_source] at h
    exact h
  have hpatch (b : Bool) : input.area (q b ⁻¹' B) =
      volume ((fun s : S => (e s).val) '' (q b ⁻¹' B)) :=
    input.area_patch e he _ (hB.preimage (hq b).borel_measurable) (hpre b)
  let T := (fun s : S => (e s).val) '' (q true ⁻¹' B)
  let F := (fun s : S => (e s).val) '' (q false ⁻¹' B)
  have hsub : input.doubleChart e he hne '' B ⊆ T ∪ UpperHalfPlane.J • F := by
    rintro z ⟨x, hx, rfl⟩
    induction x using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨b, s⟩
      have hs : s ∈ e.source := hpre b hx
      cases b
      · right
        change input.doubleChart e he hne (q false s) ∈ (fun u : ℍ => UpperHalfPlane.J • u) '' F
        exact ⟨(e s).val, ⟨s, hx, rfl⟩, (input.doubleChart_apply e he hne false s hs).symm⟩
      · left
        exact ⟨s, hx, (input.doubleChart_apply e he hne true s hs).symm⟩
  calc
    input.doubleHyperbolicModel.areaMeasure B = volume (input.doubleChart e he hne '' B) := harea B hB hBW
    _ ≤ volume (T ∪ UpperHalfPlane.J • F) := measure_mono hsub
    _ ≤ volume T + volume (UpperHalfPlane.J • F) := measure_union_le _ _
    _ = volume T + volume F := by rw [measure_smul volume UpperHalfPlane.J F]
    _ = input.area (q true ⁻¹' B) + input.area (q false ⁻¹' B) :=
      congrArg₂ (· + ·) (hpatch true).symm (hpatch false).symm
    _ = input.doubleArea B := (input.doubleArea_apply B hB).symm

/-- The actual whole double hyperbolic model has finite area, bounded by two
copies of the same supplied original finite area. -/
theorem OriginalBorderedHyperbolicInput.doubleModel_area_finite :
    input.doubleHyperbolicModel.areaMeasure univ < ⊤ := by
  have harea : input.doubleArea univ = input.area univ + input.area univ := by
    rw [input.doubleArea_apply univ MeasurableSet.univ]
    rfl
  have hle := Measure.le_iff.mp input.doubleModel_area_le_doubleArea univ MeasurableSet.univ
  rw [harea] at hle
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨input.area_finite, input.area_finite⟩)

end LowDimensionalTopology.Geometry.Surfaces
