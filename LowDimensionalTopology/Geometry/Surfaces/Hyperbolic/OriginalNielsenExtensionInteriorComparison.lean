module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionComparisonUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenInteriorMap
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardLengthMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric

/-!
# The actual interior comparison between two original Nielsen extensions

The common original surface determines a genuine analytic isometry between
the two open interiors. Its original boundary is contained in the closure of
that interior, so a continuous extension already fixes every original point.
The retractions also supply an actual global continuous map whose restriction
is this interior comparison. No global analytic continuation is assumed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

open Set
open scoped UpperHalfPlane

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {input : OriginalBorderedHyperbolicInput U A}
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}
  (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)

/-- The supplied extension metric is the original model's actual quotient
metric; completeness and the name of a metric do not substitute for this identity. -/
theorem OriginalNielsenExtension.edist_eq_model_distance (x y : Y) :
    letI := D.metric.replaceTopology D.topology_eq
    edist x y = ENNReal.ofReal (M.distance x y) := by
  exact (D.distance_whole x y).trans (M.hubbardPieceLengthInf_univ_eq_distance x y)

/-- The inherited original atlas on the actual open interior. -/
abbrev OriginalNielsenExtension.interiorAtlas : RiemannAtlas D.interiorOpen :=
  letI := RY.toRiemannAtlas.toChartedSpace
  letI := RY.toRiemannAtlas.isManifold
  RiemannAtlas.ofManifold D.interiorOpen

-- Reuse the original canonical analytic interior map from `OriginalNielsenInteriorMap`.
/-- Every original point, including boundary points, is approached by the
same original open interior inside the given extension. -/
theorem OriginalNielsenExtension.inclusion_mem_closure_interior (s : S) :
    D.inclusion s ∈ closure (D.interiorOpen : Set Y) := by
  rw [D.inclusion_eq s]
  obtain ⟨z, hz, hzs⟩ := (D.original s).property
  rw [← hzs, D.interiorOpen_eq]
  apply image_closure_subset_closure_image M.discCover_covering.continuous
  exact ⟨z, D.regular_closed.symm ▸ hz, rfl⟩

/-- Agreement with the canonical interior comparison forces agreement on the
entire original bordered surface, by continuity alone. -/
theorem OriginalNielsenExtension.fixes_original_of_eqOn_interior
    (J : C(Y, Z))
    (hJ : ∀ y : D.interiorOpen, J y.val = ((D.interiorComparison E) y).val) :
    ∀ s : S, J (D.inclusion s) = E.inclusion s := by
  let := RZ.t2Space
  have hclosed : IsClosed {y : Y | J y = E.inclusion (D.retraction y)} :=
    isClosed_eq J.continuous (E.inclusion.continuous.comp D.retraction.continuous)
  have hsubset : (D.interiorOpen : Set Y) ⊆ {y | J y = E.inclusion (D.retraction y)} := by
    intro y hy
    obtain ⟨u, hu⟩ := D.originalInterior.surjective ⟨y, hy⟩
    have hinc : D.inclusion u.val = y := by
      rw [D.inclusion_eq u.val, D.originalInterior_eq u]
      exact congrArg Subtype.val hu
    change J y = E.inclusion (D.retraction y)
    rw [← hinc, D.retraction_inclusion]
    have h := hJ (D.originalInterior u)
    have hval : (D.originalInterior u).val = D.inclusion u.val :=
      ((D.inclusion_eq u.val).trans (D.originalInterior_eq u)).symm
    rw [hval] at h
    simp only [OriginalNielsenExtension.interiorComparison, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply] at h
    exact h.trans ((E.inclusion_eq u.val).trans (E.originalInterior_eq u)).symm
  intro s
  have h := closure_minimal hsubset hclosed (D.inclusion_mem_closure_interior s)
  exact h.trans (congrArg E.inclusion (D.retraction_inclusion s))

/-- Retraction to the original surface followed by its other inclusion gives
an actual global continuous map; it is not asserted to be globally analytic. -/
def OriginalNielsenExtension.retractionMap : C(Y, Z) :=
  E.inclusion.comp D.retraction

theorem OriginalNielsenExtension.retractionMap_interior (y : D.interiorOpen) :
    D.retractionMap E y.val = ((D.interiorComparison E) y).val := by
  obtain ⟨u, rfl⟩ := D.originalInterior.surjective y
  have hinc : (D.originalInterior u).val = D.inclusion u.val :=
    ((D.inclusion_eq u.val).trans (D.originalInterior_eq u)).symm
  simp only [OriginalNielsenExtension.retractionMap, ContinuousMap.comp_apply,
    OriginalNielsenExtension.interiorComparison, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
  rw [hinc, D.retraction_inclusion, E.inclusion_eq u.val, E.originalInterior_eq u]

/-- The actual retraction comparison preserves model quotient distances on
the original interior, after identifying both supplied extension metrics. -/
theorem OriginalNielsenExtension.retractionMap_distance (y z : D.interiorOpen) :
    N.distance (D.retractionMap E y.val) (D.retractionMap E z.val) =
      M.distance y.val z.val := by
  let := D.metric.replaceTopology D.topology_eq
  let := E.metric.replaceTopology E.topology_eq
  have h := D.interiorComparison_isometry E y z
  change edist ((D.interiorComparison E) y).val ((D.interiorComparison E) z).val =
    edist y.val z.val at h
  rw [← D.retractionMap_interior E y, ← D.retractionMap_interior E z,
    E.edist_eq_model_distance, D.edist_eq_model_distance] at h
  have ht := congrArg ENNReal.toReal h
  have hN : 0 ≤ N.distance (D.retractionMap E y.val) (D.retractionMap E z.val) :=
    @dist_nonneg Z N.metricSpace.toPseudoMetricSpace _ _
  have hM : 0 ≤ M.distance y.val z.val :=
    @dist_nonneg Y M.metricSpace.toPseudoMetricSpace _ _
  rwa [ENNReal.toReal_ofReal hN, ENNReal.toReal_ofReal hM] at ht

end LowDimensionalTopology.Geometry.Surfaces
