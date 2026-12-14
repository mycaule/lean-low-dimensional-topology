module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenInteriorMap

/-!
# Canonical comparison of the original cores of two supplied extensions

The same original surface determines a homeomorphism between the actual
closed cores of any two supplied Nielsen extensions. It preserves their
given faithful metrics, and its interior agrees with the canonical analytic
interior correspondence. Extending this map to the whole surfaces remains
the separate comparison-existence problem.

The metric instances in the statements are precisely `D.metric` and
`E.metric`, with their original topologies retained by `replaceTopology`.
The records' `distance_whole` fields identify these distances with the
actual `M` and `N` BV length infima; `distance_original` identifies the
input metric with the corresponding original-region BV infimum. The proof
uses the given `isometric_original` inclusions. Local isometry of the native
covering maps remains a separate metric bridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S Y Z : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
variable {input : OriginalBorderedHyperbolicInput U A}
variable {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
variable {M : HyperbolicSurfaceModel RY} {N : HyperbolicSurfaceModel RZ}

/-- The given original inclusion is a homeomorphism onto the actual closed core. -/
def OriginalNielsenExtension.coreHomeomorph (D : OriginalNielsenExtension input M) :
    S ≃ₜ originalModelConvexCore M D.non_elementary := by
  let : MetricSpace S := input.metric.replaceTopology input.topology_eq
  let : MetricSpace Y := D.metric.replaceTopology D.topology_eq
  exact D.isometric_original.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr D.image_eq_modelConvexCore)

theorem OriginalNielsenExtension.coreHomeomorph_coe
    (D : OriginalNielsenExtension input M) (s : S) :
    (D.coreHomeomorph s).val = D.inclusion s := rfl

/-- The core parametrization retains the unchanged original distance. -/
theorem OriginalNielsenExtension.coreHomeomorph_isometry
    (D : OriginalNielsenExtension input M) :
    letI := input.metric.replaceTopology input.topology_eq
    letI := D.metric.replaceTopology D.topology_eq
    Isometry D.coreHomeomorph := by
  let := input.metric.replaceTopology input.topology_eq
  let := D.metric.replaceTopology D.topology_eq
  intro s t
  change edist (D.coreHomeomorph s).val (D.coreHomeomorph t).val = edist s t
  rw [D.coreHomeomorph_coe, D.coreHomeomorph_coe]
  exact D.isometric_original s t

/-- The two actual closed cores correspond through the same original surface. -/
def OriginalNielsenExtension.coreComparison
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    originalModelConvexCore M D.non_elementary ≃ₜ
      originalModelConvexCore N E.non_elementary :=
  D.coreHomeomorph.symm.trans E.coreHomeomorph

/-- The canonical core comparison fixes the original parametrization pointwise. -/
theorem OriginalNielsenExtension.coreComparison_original
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) (s : S) :
    (D.coreComparison E (D.coreHomeomorph s)).val = E.inclusion s := by
  change (E.coreHomeomorph (D.coreHomeomorph.symm (D.coreHomeomorph s))).val = E.inclusion s
  rw [D.coreHomeomorph.symm_apply_apply]
  exact E.coreHomeomorph_coe s

/-- The canonical core comparison is an isometry for the given `D.metric`
and `E.metric`, restricted to their actual closed cores. -/
theorem OriginalNielsenExtension.coreComparison_isometry
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    letI := D.metric.replaceTopology D.topology_eq
    letI := E.metric.replaceTopology E.topology_eq
    Isometry (D.coreComparison E) := by
  let := input.metric.replaceTopology input.topology_eq
  let := D.metric.replaceTopology D.topology_eq
  let := E.metric.replaceTopology E.topology_eq
  intro x y
  obtain ⟨s, rfl⟩ := D.coreHomeomorph.surjective x
  obtain ⟨t, rfl⟩ := D.coreHomeomorph.surjective y
  change edist (D.coreComparison E (D.coreHomeomorph s)).val
      (D.coreComparison E (D.coreHomeomorph t)).val =
    edist (D.coreHomeomorph s).val (D.coreHomeomorph t).val
  rw [D.coreComparison_original, D.coreComparison_original,
    D.coreHomeomorph_coe, D.coreHomeomorph_coe]
  exact (E.isometric_original s t).trans (D.isometric_original s t).symm

theorem OriginalNielsenExtension.interiorComparison_symm_analytic
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    RiemannAnalyticMap
      (letI := RZ.toRiemannAtlas.toChartedSpace
       letI := RZ.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold E.interiorOpen)
      (letI := RY.toRiemannAtlas.toChartedSpace
       letI := RY.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold D.interiorOpen) (D.interiorComparison E).symm :=
  D.interior_analytic.comp E.interior_inverse_analytic

/-- The closed-core correspondence has exactly the given analytic interior map. -/
theorem OriginalNielsenExtension.coreComparison_interior
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N)
    (u : U) :
    (D.coreComparison E (D.coreHomeomorph u.val)).val =
      (D.interiorComparison E (D.originalInterior u)).val := by
  rw [D.coreComparison_original, E.inclusion_eq]
  change (E.original u.val).val =
    (E.originalInterior (D.originalInterior.symm (D.originalInterior u))).val
  rw [D.originalInterior.symm_apply_apply]
  exact E.originalInterior_eq u

end LowDimensionalTopology.Geometry.Surfaces
