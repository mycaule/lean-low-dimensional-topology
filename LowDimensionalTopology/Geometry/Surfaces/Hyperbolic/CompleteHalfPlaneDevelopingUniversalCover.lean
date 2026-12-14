module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingBundle
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting
public import LowDimensionalTopology.Geometry.Surfaces.Covering.UniversalCover

/-! The existing genuine development argument on an arbitrary complete analytic
H metric atlas. Both the original double and the original boundaryless surface
supply these local data; no global developing result is a premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)
/-- An actual universal cover of the previously constructed analytic surface. -/
def CompleteHalfPlaneAtlas.universalCover :
    RiemannUniversalCover D.toRiemannSurface :=
  Classical.choice (riemannSurface_nonempty_universalCover D.toRiemannSurface)

def CompleteHalfPlaneAtlas.developingAnchor : D.universalCover.space := by
  let := D.universalCover.topology
  let := D.universalCover.simplyConnected
  exact Classical.choice inferInstance

theorem CompleteHalfPlaneAtlas.developingFrameLift_exists :
    let C := D.universalCover
    letI := C.topology
    ∃ F : C(C.space, D.DevelopingSpace), D.developingProjection ∘ F = C.projection := by
  let C := D.universalCover
  let := C.topology
  let := C.simplyConnected
  let := C.surface.toRiemannAtlas.locallyPathConnectedSpace
  let a := D.developingAnchor
  let e₀ : D.DevelopingSpace := ⟨C.projection a, (1 : NielsenDevelopingFrame)⟩
  obtain ⟨F, hF, -⟩ := D.developingProjection_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨C.projection, C.covering.continuous⟩ a e₀ rfl
  exact ⟨F, hF.2⟩

/-- The original universal projection is lifted through the actual frame covering. -/
def CompleteHalfPlaneAtlas.developingFrameLift :
    @ContinuousMap D.universalCover.space D.DevelopingSpace
      D.universalCover.topology _ :=
  Classical.choose D.developingFrameLift_exists

theorem CompleteHalfPlaneAtlas.developingFrameLift_commutes :
    D.developingProjection ∘ D.developingFrameLift =
      D.universalCover.projection :=
  Classical.choose_spec D.developingFrameLift_exists

theorem CompleteHalfPlaneAtlas.developingFrameLift_analytic :
    let C := D.universalCover
    letI := C.topology
    RiemannAnalyticMap C.surface.toRiemannAtlas D.developingAtlas
      D.developingFrameLift := by
  let := D.universalCover.topology
  apply D.developingProjection_analytic.of_comp_localHomeomorph
    D.developingProjection_isCoveringMap.isLocalHomeomorph D.developingFrameLift.continuous
  rw [D.developingFrameLift_commutes]
  exact D.universalCover.analytic_projection

theorem CompleteHalfPlaneAtlas.developingFrameLift_isLocalHomeomorph :
    letI := D.universalCover.topology
    IsLocalHomeomorph D.developingFrameLift := by
  let := D.universalCover.topology
  apply IsLocalHomeomorph.of_comp (g := D.developingProjection)
  · rw [D.developingFrameLift_commutes]
    exact D.universalCover.covering.isLocalHomeomorph
  · exact D.developingProjection_isCoveringMap.isLocalHomeomorph
  · exact D.developingFrameLift.continuous

/-- The actual development is evaluation of the constructed frame lift. -/
def CompleteHalfPlaneAtlas.developingMap : D.universalCover.space → ℍ :=
  D.developingEvaluation ∘ D.developingFrameLift

theorem CompleteHalfPlaneAtlas.developingMap_analytic :
    let C := D.universalCover
    letI := C.topology
    RiemannAnalyticMap C.surface.toRiemannAtlas (RiemannAtlas.ofManifold ℍ)
      D.developingMap := by
  let := D.universalCover.topology
  exact D.developingEvaluation_analytic.comp D.developingFrameLift_analytic

theorem CompleteHalfPlaneAtlas.developingMap_isLocalHomeomorph :
    letI := D.universalCover.topology
    IsLocalHomeomorph D.developingMap := by
  let := D.universalCover.topology
  exact D.developingEvaluation_isLocalHomeomorph.comp
    D.developingFrameLift_isLocalHomeomorph

/-- The development locally preserves precisely the specified compatible metric
relative to the actual universal projection. -/
theorem CompleteHalfPlaneAtlas.developingMap_locally_isometric
    (z : D.universalCover.space) :
    letI := D.universalCover.topology
    letI := (D.metric.replaceTopology D.topology_eq)
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (D.developingMap u) (D.developingMap v) =
        dist (D.universalCover.projection u) (D.universalCover.projection v) := by
  let := D.universalCover.topology
  let := (D.metric.replaceTopology D.topology_eq)
  let F := D.developingFrameLift
  obtain ⟨W, hW, hdist⟩ := D.developingEvaluation_locally_isometric (F z)
  refine ⟨F ⁻¹' W, F.continuous.continuousAt.preimage_mem_nhds hW, ?_⟩
  intro u hu v hv
  change dist (D.developingEvaluation (F u)) (D.developingEvaluation (F v)) = _
  rw [hdist (F u) hu (F v) hv]
  exact congrArg₂ (fun x y : S => dist x y)
    (congrFun D.developingFrameLift_commutes u)
    (congrFun D.developingFrameLift_commutes v)

end LowDimensionalTopology.Geometry.Surfaces
