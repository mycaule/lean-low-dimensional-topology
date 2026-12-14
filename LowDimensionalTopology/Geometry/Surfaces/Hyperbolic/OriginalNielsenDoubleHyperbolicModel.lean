module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDevelopingHomeomorphism
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationExactModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalMetricVariation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.PathMetric

/-!
# The actual hyperbolic model with the original whole double metric

The constructed analytic H² cover supplies an exact model. Local metric
agreement preserves actual path variation. The original length-distance field
on both literal sheets and the native H² path metric then prove both global
distance inequalities, including cross-sheet routes through the same boundary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.doubleHyperbolicModel_exists :
    ∃ M : HyperbolicSurfaceModel input.doubleRiemannSurface,
      M.halfPlaneCover = input.doubleHalfPlaneCover :=
  exists_hyperbolicSurfaceModel_halfPlaneCover_eq input.doubleRiemannSurface input.doubleHalfPlaneCover
    input.doubleHalfPlaneCover_isCoveringMap input.doubleHalfPlaneCover_analytic input.doubleHalfPlaneCover_surjective

def OriginalGeodesicBoundaryInput.doubleHyperbolicModel : HyperbolicSurfaceModel input.doubleRiemannSurface :=
  Classical.choose input.doubleHyperbolicModel_exists

theorem OriginalGeodesicBoundaryInput.doubleHyperbolicModel_halfPlaneCover :
    input.doubleHyperbolicModel.halfPlaneCover = input.doubleHalfPlaneCover :=
  Classical.choose_spec input.doubleHyperbolicModel_exists

/-- The original physical metric and the actual quotient metric agree locally;
the latter is read in its genuine orbit carrier so no two metric instances on
the same carrier are silently conflated. -/
theorem OriginalGeodesicBoundaryInput.doubleOrbitMap_local_edist
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover)
    (a : BoundaryDouble S (U : Set S)ᶜ) :
    letI := input.doubleMetric
    letI := M.orbitMetricSpace
    ∃ W ∈ 𝓝 a, ∀ x ∈ W, ∀ y ∈ W,
      edist x y = edist (M.orbitHomeomorph.symm x) (M.orbitHomeomorph.symm y) := by
  let := input.doubleMetric
  let := M.orbitMetricSpace
  obtain ⟨z, hz⟩ := input.doubleHalfPlaneCover_surjective a
  obtain ⟨e, hze, hpe⟩ := input.doubleHalfPlaneCover_isCoveringMap.isLocalHomeomorph z
  obtain ⟨Wp, hWp, hpdist⟩ := input.doubleHalfPlaneCover_locally_isometric z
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

/-- Each same original complete length-metric sheet is nonexpanding into
the actual quotient model; all original points, including the seam, are retained. -/
theorem OriginalGeodesicBoundaryInput.doubleSheet_model_distance_le
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover) (b : Bool) (s t : S) :
    letI := input.metric.replaceTopology input.topology_eq
    M.distance
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, t) : BoundaryDouble S (U : Set S)ᶜ) ≤ dist s t := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  let := M.orbitMetricSpace
  let q : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun x => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, x)
  have hq : Isometry q := input.doubleMetric_sheet_isometry b
  have hlocal (z : S) : ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      edist u v = edist (M.orbitHomeomorph.symm (q u)) (M.orbitHomeomorph.symm (q v)) := by
    obtain ⟨W, hW, hdist⟩ := input.doubleOrbitMap_local_edist M hM (q z)
    refine ⟨q ⁻¹' W, hq.continuous.continuousAt.preimage_mem_nhds hW, ?_⟩
    intro u hu v hv
    exact (hq.edist_eq u v).symm.trans (hdist (q u) hu (q v) hv)
  have hLip := Auxiliary.Topology.local_isometry_lipschitz_of_length_distance
    input.length_distance (M.orbitHomeomorph.symm ∘ q) hlocal
  have h := hLip.dist_le_mul s t
  change M.distance (q s) (q t) ≤ (1 : ℝ) * dist s t at h
  simpa only [one_mul] using h

/-- The constructed H² cover is globally nonexpanding for the original double metric.
The native H² path-length identity is used explicitly. -/
theorem OriginalGeodesicBoundaryInput.doubleHalfPlaneCover_lipschitz :
    letI := input.doubleMetric
    LipschitzWith 1 input.doubleHalfPlaneCover := by
  let := input.doubleMetric
  apply Auxiliary.Topology.local_isometry_lipschitz_of_length_distance
    Hyperbolic.halfPlane_edist_eq_iInf_path_variation
  intro z
  obtain ⟨W, hW, hdist⟩ := input.doubleHalfPlaneCover_locally_isometric z
  refine ⟨W, hW, ?_⟩
  intro u hu v hv
  rw [edist_dist, edist_dist, hdist u hu v hv]

/-- Global nonexpansion of the actual cover and the actual nearest fiber
realization give one inequality between the two whole-surface metrics. -/
theorem OriginalGeodesicBoundaryInput.double_distance_le_model
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover)
    (x y : BoundaryDouble S (U : Set S)ᶜ) :
    letI := input.doubleMetric
    dist x y ≤ M.distance x y := by
  let := input.doubleMetric
  obtain ⟨z, hz⟩ := input.doubleHalfPlaneCover_surjective x
  obtain ⟨w, hw, hd⟩ := M.exists_distance_realizing_halfPlane_lift z y
  have hwP : input.doubleHalfPlaneCover w = y := hM ▸ hw
  have hdP : M.distance x y = dist z w := by simpa only [hM, hz] using hd
  have h := input.doubleHalfPlaneCover_lipschitz.dist_le_mul z w
  have hbound : dist x y ≤ dist z w := by
    simpa only [NNReal.coe_one, one_mul, hz, hwP] using h
  exact hbound.trans_eq hdP.symm

/-- The original length-distance property on both original sheets controls
cross-sheet distances via the literal same-boundary gluing infimum. -/
theorem OriginalGeodesicBoundaryInput.double_model_distance_le
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover)
    (x y : BoundaryDouble S (U : Set S)ᶜ) :
    letI := input.doubleMetric
    M.distance x y ≤ dist x y := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  let := M.orbitMetricSpace
  let : Nonempty {b : S // b ∉ U} := input.boundary_nonempty.to_subtype
  let q : Bool → S → BoundaryDouble S (U : Set S)ᶜ :=
    fun b s => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s)
  have hsame (b : Bool) (s t : S) : M.distance (q b s) (q b t) ≤ dist (q b s) (q b t) := by
    exact (input.doubleSheet_model_distance_le M hM b s t).trans_eq
      ((input.doubleMetric_sheet_isometry b).dist_eq s t).symm
  have hcross (s t : S) : M.distance (q true s) (q false t) ≤ dist (q true s) (q false t) := by
    rw [input.doubleMetric_cross_dist s t]
    apply le_ciInf
    intro b
    have hglue : q true b.val = q false b.val := Quotient.sound ⟨rfl, Or.inr b.property⟩
    have htri : M.distance (q true s) (q false t) ≤
        M.distance (q true s) (q true b.val) + M.distance (q true b.val) (q false t) :=
      dist_triangle (M.orbitHomeomorph.symm (q true s))
        (M.orbitHomeomorph.symm (q true b.val)) (M.orbitHomeomorph.symm (q false t))
    rw [hglue] at htri
    have hleft := input.doubleSheet_model_distance_le M hM true s b.val
    have hright := input.doubleSheet_model_distance_le M hM false b.val t
    change M.distance (q true s) (q true b.val) ≤ dist s b.val at hleft
    change M.distance (q false b.val) (q false t) ≤ dist b.val t at hright
    rw [hglue] at hleft
    exact htri.trans (by simpa only [dist_comm b.val t] using add_le_add hleft hright)
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      rcases x with ⟨b, s⟩
      rcases y with ⟨c, t⟩
      cases b <;> cases c
      · exact hsame false s t
      · have h := hcross t s
        have hm : M.distance (q false s) (q true t) = M.distance (q true t) (q false s) :=
          dist_comm (M.orbitHomeomorph.symm (q false s)) (M.orbitHomeomorph.symm (q true t))
        change M.distance (q false s) (q true t) ≤ dist (q false s) (q true t)
        calc
          M.distance (q false s) (q true t) = M.distance (q true t) (q false s) := hm
          _ ≤ dist (q true t) (q false s) := h
          _ = dist (q false s) (q true t) := dist_comm _ _
      · exact hcross s t
      · exact hsame true s t

/-- The canonical quotient metric of the constructed model is exactly the
original physical double metric on all pairs, including opposite sheets. -/
theorem OriginalGeodesicBoundaryInput.double_model_distance_eq
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover)
    (x y : BoundaryDouble S (U : Set S)ᶜ) :
    letI := input.doubleMetric
    M.distance x y = dist x y := by
  let := input.doubleMetric
  exact le_antisymm (input.double_model_distance_le M hM x y) (input.double_distance_le_model M hM x y)

/-- Both original sheets retain exactly the supplied original metric in the
constructed quotient model, including all retained boundary points. -/
theorem OriginalGeodesicBoundaryInput.doubleSheet_model_isometry
    (M : HyperbolicSurfaceModel input.doubleRiemannSurface)
    (hM : M.halfPlaneCover = input.doubleHalfPlaneCover) (b : Bool) :
    letI := input.metric.replaceTopology input.topology_eq
    letI := M.metricSpace
    Isometry (α := S) (β := BoundaryDouble S (U : Set S)ᶜ) (fun s : S =>
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)) := by
  let := input.metric.replaceTopology input.topology_eq
  let := M.metricSpace
  apply Isometry.of_dist_eq
  intro s t
  change M.distance
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, t) : BoundaryDouble S (U : Set S)ᶜ) = dist s t
  have hsheet : input.doubleMetric.dist
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, t) : BoundaryDouble S (U : Set S)ᶜ) = dist s t := by
    let := input.doubleMetric
    exact (input.doubleMetric_sheet_isometry b).dist_eq s t
  exact (input.double_model_distance_eq M hM _ _).trans hsheet

end LowDimensionalTopology.Geometry.Surfaces
