module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleMetricCharts

/-! The actual original double supplies the shared developing data. The old
chart index and original chart-analyticity proof are preserved unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
def OriginalGeodesicBoundaryInput.DoubleChartIndex : Type :=
  {e : OpenPartialHomeomorph S originalBorderedHalfPlane // e ∈ input.charts ∧ e.source.Nonempty}

def OriginalGeodesicBoundaryInput.doubleChartOfIndex (i : input.DoubleChartIndex) :
    OpenPartialHomeomorph (BoundaryDouble S (U : Set S)ᶜ) ℍ :=
  input.doubleChart i.val i.property.1 i.property.2

theorem OriginalGeodesicBoundaryInput.doubleChartOfIndex_contMDiffAt
    (i : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChartOfIndex i).source) :
    let := input.doubleAtlas.toChartedSpace
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (input.doubleChartOfIndex i) x := by
  let := input.doubleAtlas.toChartedSpace
  let := input.doubleAtlas.isManifold
  let c := input.doubleComplexChart i.val i.property.1 i.property.2
  have hc : c ∈ input.doubleAtlas.charts := ⟨i.val, i.property.1, i.property.2, rfl⟩
  have hxc : x ∈ c.source :=
    (input.doubleComplexChart_source i.val i.property.1 i.property.2).symm ▸ hx
  have hmax : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (BoundaryDouble S (U : Set S)ᶜ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).subset_maximalAtlas hc
  have hcc := contMDiffAt_of_mem_maximalAtlas hmax hxc
  have hpos : 0 < (c x).im := (input.doubleChartOfIndex i x).im_pos
  have hcomp := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hpos).comp x hcc
  convert hcomp using 1
  funext y
  change input.doubleChartOfIndex i y = UpperHalfPlane.ofComplex (input.doubleChartOfIndex i y)
  exact (UpperHalfPlane.ofComplex_apply _).symm

/-- The already-constructed original double supplies every raw local field.
There is no global developing-map or whole-length-distance premise. -/
def OriginalGeodesicBoundaryInput.developingAtlasData :
    CompleteHalfPlaneAtlas (BoundaryDouble S (U : Set S)ᶜ) where
  toRiemannSurface := input.doubleRiemannSurface
  metric := input.doubleMetric
  topology_eq := input.doubleMetric_topology.symm
  complete := input.doubleMetric_complete
  index := input.DoubleChartIndex
  halfChart := input.doubleChartOfIndex
  halfChart_cover x := by
    obtain ⟨e, he, hne, hx⟩ := input.doubleChart_cover x
    exact ⟨⟨e, he, hne⟩, hx⟩
  halfChart_contMDiffAt := input.doubleChartOfIndex_contMDiffAt
  halfChart_locally_isometric i x hx :=
    input.doubleChart_locally_isometric i.val i.property.1 i.property.2 x hx

end LowDimensionalTopology.Geometry.Surfaces
