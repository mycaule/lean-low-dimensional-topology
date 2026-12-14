module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingHomeomorphism
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationExactModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.PathMetric

/-! The genuine analytic H-cover produces an exact quotient model. Global
metric identification uses the actual original length-distance identity,
separately from the complete local-H data used to construct development. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)
theorem CompleteHalfPlaneAtlas.hyperbolicModel_exists :
    ∃ M : HyperbolicSurfaceModel D.toRiemannSurface,
      M.halfPlaneCover = D.halfPlaneCover :=
  exists_hyperbolicSurfaceModel_halfPlaneCover_eq D.toRiemannSurface D.halfPlaneCover
    D.halfPlaneCover_isCoveringMap D.halfPlaneCover_analytic D.halfPlaneCover_surjective

def CompleteHalfPlaneAtlas.hyperbolicModel : HyperbolicSurfaceModel D.toRiemannSurface :=
  Classical.choose D.hyperbolicModel_exists

theorem CompleteHalfPlaneAtlas.hyperbolicModel_halfPlaneCover :
    D.hyperbolicModel.halfPlaneCover = D.halfPlaneCover :=
  Classical.choose_spec D.hyperbolicModel_exists

/-- The original physical metric and the actual quotient metric agree locally;
the latter is read in its genuine orbit carrier so no two metric instances on
the same carrier are silently conflated. -/
theorem CompleteHalfPlaneAtlas.orbitMap_local_edist
    (M : HyperbolicSurfaceModel D.toRiemannSurface)
    (hM : M.halfPlaneCover = D.halfPlaneCover)
    (a : S) :
    letI := (D.metric.replaceTopology D.topology_eq)
    letI := M.orbitMetricSpace
    ∃ W ∈ 𝓝 a, ∀ x ∈ W, ∀ y ∈ W,
      edist x y = edist (M.orbitHomeomorph.symm x) (M.orbitHomeomorph.symm y) := by
  let := (D.metric.replaceTopology D.topology_eq)
  let := M.orbitMetricSpace
  obtain ⟨z, hz⟩ := D.halfPlaneCover_surjective a
  obtain ⟨e, hze, hpe⟩ := D.halfPlaneCover_isCoveringMap.isLocalHomeomorph z
  obtain ⟨Wp, hWp, hpdist⟩ := D.halfPlaneCover_locally_isometric z
  obtain ⟨r, hr, hmdist⟩ := M.exists_halfPlaneCover_isometryOn_ball z
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hWp (inter_mem (Metric.ball_mem_nhds z hr) (e.open_source.mem_nhds hze)))
  have hballE : Metric.ball z s ⊆ e.source := fun _ hu => (hball hu).2.2
  have hWo : IsOpen (e '' Metric.ball z s) := e.isOpen_image_of_subset_source Metric.isOpen_ball hballE
  have haW : a ∈ e '' Metric.ball z s := ⟨z, Metric.mem_ball_self hs, by rw [← hpe]; exact hz⟩
  refine ⟨e '' Metric.ball z s, hWo.mem_nhds haW, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hp : dist (e u) (e v) = dist u v := by
    rw [← hpe]
    exact hpdist u (hball hu).1 v (hball hv).1
  have hm : dist (M.orbitHomeomorph.symm (e u)) (M.orbitHomeomorph.symm (e v)) = dist u v := by
    change M.distance (e u) (e v) = dist u v
    rw [← hpe, ← hM]
    exact hmdist u (hball hu).2.1 v (hball hv).2.1
  rw [edist_dist, edist_dist, hp, hm]

/-- The constructed H² cover is globally nonexpanding for the original compatible metric.
The native H² path-length identity is used explicitly. -/
theorem CompleteHalfPlaneAtlas.halfPlaneCover_lipschitz :
    letI := (D.metric.replaceTopology D.topology_eq)
    LipschitzWith 1 D.halfPlaneCover := by
  let := (D.metric.replaceTopology D.topology_eq)
  apply Auxiliary.Topology.local_isometry_lipschitz_of_length_distance
    Hyperbolic.halfPlane_edist_eq_iInf_path_variation
  intro z
  obtain ⟨W, hW, hdist⟩ := D.halfPlaneCover_locally_isometric z
  refine ⟨W, hW, ?_⟩
  intro u hu v hv
  rw [edist_dist, edist_dist, hdist u hu v hv]

/-- Global nonexpansion of the actual cover and the actual nearest fiber
realization give one inequality between the two whole-surface metrics. -/
theorem CompleteHalfPlaneAtlas.distance_le_model
    (M : HyperbolicSurfaceModel D.toRiemannSurface)
    (hM : M.halfPlaneCover = D.halfPlaneCover)
    (x y : S) :
    letI := (D.metric.replaceTopology D.topology_eq)
    dist x y ≤ M.distance x y := by
  let := (D.metric.replaceTopology D.topology_eq)
  obtain ⟨z, hz⟩ := D.halfPlaneCover_surjective x
  obtain ⟨w, hw, hd⟩ := M.exists_distance_realizing_halfPlane_lift z y
  have hwP : D.halfPlaneCover w = y := hM ▸ hw
  have hdP : M.distance x y = dist z w := by simpa only [hM, hz] using hd
  have h := D.halfPlaneCover_lipschitz.dist_le_mul z w
  have hbound : dist x y ≤ dist z w := by
    simpa only [NNReal.coe_one, one_mul, hz, hwP] using h
  exact hbound.trans_eq hdP.symm

/-- The actual source length metric is nonexpanding into the genuine quotient
metric. The latter is read on its actual orbit carrier. -/
theorem CompleteHalfPlaneAtlas.model_distance_le_of_length
    (M : HyperbolicSurfaceModel D.toRiemannSurface)
    (hM : M.halfPlaneCover = D.halfPlaneCover)
    (hlength : letI := D.metric.replaceTopology D.topology_eq
      ∀ x y : S, edist x y = ⨅ γ : Path x y, eVariationOn γ univ)
    (x y : S) : M.distance x y ≤ D.metric.dist x y := by
  let := D.metric.replaceTopology D.topology_eq
  let := M.orbitMetricSpace
  have hLip := Auxiliary.Topology.local_isometry_lipschitz_of_length_distance
    hlength M.orbitHomeomorph.symm (D.orbitMap_local_edist M hM)
  have h := hLip.dist_le_mul x y
  change M.distance x y ≤ (1 : ℝ) * dist x y at h
  simpa only [one_mul] using h

/-- The actual quotient metric equals the original complete length metric on
all pairs. Local equality alone is not used as a global-distance premise. -/
theorem CompleteHalfPlaneAtlas.model_distance_eq_of_length
    (M : HyperbolicSurfaceModel D.toRiemannSurface)
    (hM : M.halfPlaneCover = D.halfPlaneCover)
    (hlength : letI := D.metric.replaceTopology D.topology_eq
      ∀ x y : S, edist x y = ⨅ γ : Path x y, eVariationOn γ univ)
    (x y : S) : M.distance x y = D.metric.dist x y :=
  le_antisymm (D.model_distance_le_of_length M hM hlength x y) (D.distance_le_model M hM x y)

end LowDimensionalTopology.Geometry.Surfaces
