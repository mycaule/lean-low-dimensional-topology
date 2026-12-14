module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingPathLifting
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingHomeomorphism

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
theorem OriginalGeodesicBoundaryInput.doubleDevelopingMap_homeomorph_exists :
    letI := input.doubleUniversalCover.topology
    ∃ E : input.doubleUniversalCover.space ≃ₜ ℍ,
      (E : input.doubleUniversalCover.space → ℍ) = input.doubleDevelopingMap :=
  input.developingAtlasData.developingMap_homeomorph_exists

def OriginalGeodesicBoundaryInput.doubleDevelopingHomeomorph :
    @Homeomorph input.doubleUniversalCover.space ℍ input.doubleUniversalCover.topology _ :=
  input.developingAtlasData.developingHomeomorph

theorem OriginalGeodesicBoundaryInput.doubleDevelopingHomeomorph_coe :
    (input.doubleDevelopingHomeomorph : input.doubleUniversalCover.space → ℍ) =
      input.doubleDevelopingMap :=
  input.developingAtlasData.developingHomeomorph_coe

theorem OriginalGeodesicBoundaryInput.doubleDevelopingHomeomorph_analytic :
    letI := input.doubleUniversalCover.topology
    RiemannAnalyticMap input.doubleUniversalCover.surface.toRiemannAtlas (RiemannAtlas.ofManifold ℍ)
      input.doubleDevelopingHomeomorph :=
  input.developingAtlasData.developingHomeomorph_analytic

theorem OriginalGeodesicBoundaryInput.doubleDevelopingHomeomorph_symm_analytic :
    letI := input.doubleUniversalCover.topology
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) input.doubleUniversalCover.surface.toRiemannAtlas
      input.doubleDevelopingHomeomorph.symm :=
  input.developingAtlasData.developingHomeomorph_symm_analytic

def OriginalGeodesicBoundaryInput.doubleHalfPlaneCover : ℍ → BoundaryDouble S (U : Set S)ᶜ :=
  input.developingAtlasData.halfPlaneCover

theorem OriginalGeodesicBoundaryInput.doubleHalfPlaneCover_isCoveringMap :
    IsCoveringMap input.doubleHalfPlaneCover :=
  input.developingAtlasData.halfPlaneCover_isCoveringMap

theorem OriginalGeodesicBoundaryInput.doubleHalfPlaneCover_analytic :
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) input.doubleAtlas input.doubleHalfPlaneCover :=
  input.developingAtlasData.halfPlaneCover_analytic

theorem OriginalGeodesicBoundaryInput.doubleHalfPlaneCover_surjective :
    Function.Surjective input.doubleHalfPlaneCover :=
  input.developingAtlasData.halfPlaneCover_surjective

theorem OriginalGeodesicBoundaryInput.doubleHalfPlaneCover_locally_isometric (z : ℍ) :
    letI := input.doubleMetric
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (input.doubleHalfPlaneCover u) (input.doubleHalfPlaneCover v) = dist u v :=
  input.developingAtlasData.halfPlaneCover_locally_isometric z
end LowDimensionalTopology.Geometry.Surfaces
