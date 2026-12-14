module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingBundle
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingUniversalCover

/-! The original public developing API, now supplied by the shared proof on
the actual original double. Full mathematical contracts are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
def OriginalGeodesicBoundaryInput.doubleUniversalCover :
    RiemannUniversalCover input.doubleRiemannSurface :=
  input.developingAtlasData.universalCover

def OriginalGeodesicBoundaryInput.doubleDevelopingAnchor : input.doubleUniversalCover.space :=
  input.developingAtlasData.developingAnchor

theorem OriginalGeodesicBoundaryInput.doubleDevelopingFrameLift_exists :
    let C := input.doubleUniversalCover
    letI := C.topology
    ∃ F : C(C.space, input.DevelopingSpace), input.developingProjection ∘ F = C.projection :=
  input.developingAtlasData.developingFrameLift_exists

def OriginalGeodesicBoundaryInput.doubleDevelopingFrameLift :
    @ContinuousMap input.doubleUniversalCover.space input.DevelopingSpace
      input.doubleUniversalCover.topology _ :=
  input.developingAtlasData.developingFrameLift

theorem OriginalGeodesicBoundaryInput.doubleDevelopingFrameLift_commutes :
    input.developingProjection ∘ input.doubleDevelopingFrameLift =
      input.doubleUniversalCover.projection :=
  input.developingAtlasData.developingFrameLift_commutes

theorem OriginalGeodesicBoundaryInput.doubleDevelopingFrameLift_analytic :
    let C := input.doubleUniversalCover
    letI := C.topology
    RiemannAnalyticMap C.surface.toRiemannAtlas input.developingAtlas
      input.doubleDevelopingFrameLift :=
  input.developingAtlasData.developingFrameLift_analytic

theorem OriginalGeodesicBoundaryInput.doubleDevelopingFrameLift_isLocalHomeomorph :
    letI := input.doubleUniversalCover.topology
    IsLocalHomeomorph input.doubleDevelopingFrameLift :=
  input.developingAtlasData.developingFrameLift_isLocalHomeomorph

def OriginalGeodesicBoundaryInput.doubleDevelopingMap : input.doubleUniversalCover.space → ℍ :=
  input.developingAtlasData.developingMap

theorem OriginalGeodesicBoundaryInput.doubleDevelopingMap_analytic :
    let C := input.doubleUniversalCover
    letI := C.topology
    RiemannAnalyticMap C.surface.toRiemannAtlas (RiemannAtlas.ofManifold ℍ)
      input.doubleDevelopingMap :=
  input.developingAtlasData.developingMap_analytic

theorem OriginalGeodesicBoundaryInput.doubleDevelopingMap_isLocalHomeomorph :
    letI := input.doubleUniversalCover.topology
    IsLocalHomeomorph input.doubleDevelopingMap :=
  input.developingAtlasData.developingMap_isLocalHomeomorph

theorem OriginalGeodesicBoundaryInput.doubleDevelopingMap_locally_isometric
    (z : input.doubleUniversalCover.space) :
    letI := input.doubleUniversalCover.topology
    letI := input.doubleMetric
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (input.doubleDevelopingMap u) (input.doubleDevelopingMap v) =
        dist (input.doubleUniversalCover.projection u) (input.doubleUniversalCover.projection v) :=
  input.developingAtlasData.developingMap_locally_isometric z
end LowDimensionalTopology.Geometry.Surfaces
