module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingPathLifting
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.BasedContractionDevelopment
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.StraightContraction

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
/-- Completeness of the original metric makes the actual universal development
a global homeomorphism onto the entire upper half-plane. -/
theorem CompleteHalfPlaneAtlas.developingMap_homeomorph_exists :
    letI := D.universalCover.topology
    ∃ E : D.universalCover.space ≃ₜ ℍ,
      (E : D.universalCover.space → ℍ) = D.developingMap := by
  let := D.universalCover.topology
  let := D.universalCover.surface.t2Space
  let := D.universalCover.surface.connectedSpace
  let c₀ := D.developingAnchor
  let z := D.developingMap c₀
  apply Auxiliary.Topology.homeomorph_of_based_contraction_lifts D.developingMap
    D.developingMap_isLocalHomeomorph c₀ (halfPlaneStraightContraction z)
  · exact halfPlaneStraightContraction_one z
  · exact halfPlaneStraightContraction_base z
  · intro x
    obtain ⟨K, hK⟩ := halfPlaneStraightCurve_lipschitz z x
    have h₀ : D.developingMap c₀ = halfPlaneStraightCurve z x 0 :=
      ((halfPlaneStraightCurve_unit z x 0).trans (halfPlaneStraightContraction_zero z x)).symm
    obtain ⟨Γ, hΓ, hΓ₀⟩ := D.developing_lift_lipschitz_curve
      (halfPlaneStraightCurve z x) K hK c₀ h₀
    refine ⟨Γ, ?_, hΓ₀⟩
    funext t
    exact (congrFun hΓ t).trans (halfPlaneStraightCurve_unit z x t)

/-- The genuine global development, with its original pointwise map retained. -/
def CompleteHalfPlaneAtlas.developingHomeomorph :
    @Homeomorph D.universalCover.space ℍ D.universalCover.topology _ :=
  Classical.choose D.developingMap_homeomorph_exists

theorem CompleteHalfPlaneAtlas.developingHomeomorph_coe :
    (D.developingHomeomorph : D.universalCover.space → ℍ) =
      D.developingMap :=
  Classical.choose_spec D.developingMap_homeomorph_exists

theorem CompleteHalfPlaneAtlas.developingHomeomorph_analytic :
    letI := D.universalCover.topology
    RiemannAnalyticMap D.universalCover.surface.toRiemannAtlas (RiemannAtlas.ofManifold ℍ)
      D.developingHomeomorph := by
  let := D.universalCover.topology
  rw [D.developingHomeomorph_coe]
  exact D.developingMap_analytic

theorem CompleteHalfPlaneAtlas.developingHomeomorph_symm_analytic :
    letI := D.universalCover.topology
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) D.universalCover.surface.toRiemannAtlas
      D.developingHomeomorph.symm := by
  let := D.universalCover.topology
  exact riemannAnalyticMap_homeomorph_symm D.developingHomeomorph
    D.developingHomeomorph_analytic

/-- A real analytic H² covering of the same original surface, now actually constructed. -/
def CompleteHalfPlaneAtlas.halfPlaneCover : ℍ → S := by
  let := D.universalCover.topology
  exact D.universalCover.projection ∘ D.developingHomeomorph.symm

theorem CompleteHalfPlaneAtlas.halfPlaneCover_isCoveringMap :
    IsCoveringMap D.halfPlaneCover := by
  let := D.universalCover.topology
  exact D.universalCover.covering.comp_homeomorph D.developingHomeomorph.symm

theorem CompleteHalfPlaneAtlas.halfPlaneCover_analytic :
    RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) D.toRiemannAtlas D.halfPlaneCover := by
  let := D.universalCover.topology
  exact D.universalCover.analytic_projection.comp D.developingHomeomorph_symm_analytic

theorem CompleteHalfPlaneAtlas.halfPlaneCover_surjective :
    Function.Surjective D.halfPlaneCover := by
  let := D.universalCover.topology
  exact D.universalCover.surjective.comp D.developingHomeomorph.symm.surjective

/-- The constructed cover locally preserves the specified complete metric. -/
theorem CompleteHalfPlaneAtlas.halfPlaneCover_locally_isometric (z : ℍ) :
    letI := (D.metric.replaceTopology D.topology_eq)
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (D.halfPlaneCover u) (D.halfPlaneCover v) = dist u v := by
  let := D.universalCover.topology
  let := (D.metric.replaceTopology D.topology_eq)
  let E := D.developingHomeomorph
  obtain ⟨W, hW, hdist⟩ := D.developingMap_locally_isometric (E.symm z)
  refine ⟨E.symm ⁻¹' W, E.symm.continuous.continuousAt.preimage_mem_nhds hW, ?_⟩
  intro u hu v hv
  change dist (D.universalCover.projection (E.symm u))
    (D.universalCover.projection (E.symm v)) = dist u v
  have h := (hdist (E.symm u) hu (E.symm v) hv).symm
  have huE : D.developingMap (E.symm u) = u := by
    rw [← D.developingHomeomorph_coe]
    exact E.apply_symm_apply u
  have hvE : D.developingMap (E.symm v) = v := by
    rw [← D.developingHomeomorph_coe]
    exact E.apply_symm_apply v
  exact h.trans (congrArg₂ dist huE hvE)

end LowDimensionalTopology.Geometry.Surfaces
