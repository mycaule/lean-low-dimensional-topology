module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenHalfPlaneAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.Developing.AnalyticFrames

/-! The original public transition-germ API, supplied by the shared developing
proof on the actual original double. Full mathematical contracts are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
theorem OriginalGeodesicBoundaryInput.doubleTransition_locally_isometric
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (a : ℍ)
    (ha : a ∈ (input.doubleTransition e he hne f hf hnf).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball a r, ∀ w ∈ Metric.ball a r,
      dist (input.doubleTransition e he hne f hf hnf z)
        (input.doubleTransition e he hne f hf hnf w) = dist z w :=
  input.developingAtlasData.transition_locally_isometric ⟨e, he, hne⟩ ⟨f, hf, hnf⟩ a ha

theorem OriginalGeodesicBoundaryInput.doubleTransition_existsUnique_isometry_germ
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (a : ℍ)
    (ha : a ∈ (input.doubleTransition e he hne f hf hnf).source) :
    ∃! g : halfPlaneAnalyticIsometryGroup,
      (g.val : ℍ → ℍ) =ᶠ[𝓝 a] (input.doubleTransition e he hne f hf hnf) :=
  input.developingAtlasData.transition_existsUnique_isometry_germ ⟨e, he, hne⟩ ⟨f, hf, hnf⟩ a ha

def OriginalGeodesicBoundaryInput.doubleTransitionIsometryGerm
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty)
    (a : (input.doubleTransition e he hne f hf hnf).source) : halfPlaneAnalyticIsometryGroup :=
  input.developingAtlasData.transitionIsometryGerm ⟨e, he, hne⟩ ⟨f, hf, hnf⟩ a

theorem OriginalGeodesicBoundaryInput.doubleTransitionIsometryGerm_spec
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty)
    (a : (input.doubleTransition e he hne f hf hnf).source) :
    ((input.doubleTransitionIsometryGerm e he hne f hf hnf a).val : ℍ → ℍ) =ᶠ[𝓝 a.val]
      (input.doubleTransition e he hne f hf hnf) :=
  input.developingAtlasData.transitionIsometryGerm_spec ⟨e, he, hne⟩ ⟨f, hf, hnf⟩ a

theorem OriginalGeodesicBoundaryInput.doubleTransitionIsometryGerm_isLocallyConstant
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) :
    IsLocallyConstant (input.doubleTransitionIsometryGerm e he hne f hf hnf) :=
  input.developingAtlasData.transitionIsometryGerm_isLocallyConstant ⟨e, he, hne⟩ ⟨f, hf, hnf⟩

def OriginalGeodesicBoundaryInput.doubleChartOverlap (i j : input.DoubleChartIndex) :
    TopologicalSpace.Opens (BoundaryDouble S (U : Set S)ᶜ) :=
  input.developingAtlasData.chartOverlap i j

def OriginalGeodesicBoundaryInput.doubleOverlapCoordinate (i j : input.DoubleChartIndex)
    (x : input.doubleChartOverlap i j) :
    (input.doubleTransition i.val i.property.1 i.property.2 j.val j.property.1 j.property.2).source :=
  input.developingAtlasData.overlapCoordinate i j x

theorem OriginalGeodesicBoundaryInput.doubleOverlapCoordinate_continuous (i j : input.DoubleChartIndex) :
    Continuous (input.doubleOverlapCoordinate i j) :=
  input.developingAtlasData.overlapCoordinate_continuous i j

def OriginalGeodesicBoundaryInput.doubleChangeIsometry (i j : input.DoubleChartIndex)
    (x : input.doubleChartOverlap i j) : halfPlaneAnalyticIsometryGroup :=
  input.developingAtlasData.changeIsometry i j x

theorem OriginalGeodesicBoundaryInput.doubleChangeIsometry_spec (i j : input.DoubleChartIndex)
    (x : input.doubleChartOverlap i j) :
    ((input.doubleChangeIsometry i j x).val : ℍ → ℍ) =ᶠ[𝓝 (input.doubleChartOfIndex i x.val)]
      (input.doubleTransition i.val i.property.1 i.property.2 j.val j.property.1 j.property.2) :=
  input.developingAtlasData.changeIsometry_spec i j x

theorem OriginalGeodesicBoundaryInput.doubleChangeIsometry_isLocallyConstant (i j : input.DoubleChartIndex) :
    IsLocallyConstant (input.doubleChangeIsometry i j) :=
  input.developingAtlasData.changeIsometry_isLocallyConstant i j

theorem OriginalGeodesicBoundaryInput.doubleChangeIsometry_apply (i j : input.DoubleChartIndex)
    (x : input.doubleChartOverlap i j) :
    (input.doubleChangeIsometry i j x).val (input.doubleChartOfIndex i x.val) =
      input.doubleChartOfIndex j x.val :=
  input.developingAtlasData.changeIsometry_apply i j x

theorem OriginalGeodesicBoundaryInput.doubleChangeIsometry_cocycle
    (i j k : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hxi : x ∈ (input.doubleChartOfIndex i).source)
    (hxj : x ∈ (input.doubleChartOfIndex j).source)
    (hxk : x ∈ (input.doubleChartOfIndex k).source) :
    input.doubleChangeIsometry j k ⟨x, hxj, hxk⟩ * input.doubleChangeIsometry i j ⟨x, hxi, hxj⟩ =
      input.doubleChangeIsometry i k ⟨x, hxi, hxk⟩ :=
  input.developingAtlasData.changeIsometry_cocycle i j k x hxi hxj hxk

theorem OriginalGeodesicBoundaryInput.doubleChangeIsometry_self
    (i : input.DoubleChartIndex) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChartOfIndex i).source) : input.doubleChangeIsometry i i ⟨x, hx, hx⟩ = 1 :=
  input.developingAtlasData.changeIsometry_self i x hx
end LowDimensionalTopology.Geometry.Surfaces
