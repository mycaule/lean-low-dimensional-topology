module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension

/-!
# The original analytic interior correspondence

These existing interfaces are factored out of the original comparison modules
without changing their full names or types. The metric proof uses the same
original isometric inclusions directly. Both the closed-core comparison
and the global comparison proof reuse them, independently of the conditional
extension-construction consumer.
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

/-- The canonical correspondence between the actual open original interiors. -/
def OriginalNielsenExtension.interiorComparison
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    D.interiorOpen ≃ₜ E.interiorOpen :=
  D.originalInterior.symm.trans E.originalInterior

theorem OriginalNielsenExtension.interiorComparison_analytic
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    RiemannAnalyticMap
      (letI := RY.toRiemannAtlas.toChartedSpace
       letI := RY.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold D.interiorOpen)
      (letI := RZ.toRiemannAtlas.toChartedSpace
       letI := RZ.toRiemannAtlas.isManifold
       RiemannAtlas.ofManifold E.interiorOpen) (D.interiorComparison E) :=
  E.interior_analytic.comp D.interior_inverse_analytic

/-- The interior comparison preserves the ambient extension distances, with
both distances identified with the same original metric. -/
theorem OriginalNielsenExtension.interiorComparison_isometry
    (D : OriginalNielsenExtension input M) (E : OriginalNielsenExtension input N) :
    letI := D.metric.replaceTopology D.topology_eq
    letI := E.metric.replaceTopology E.topology_eq
    Isometry (D.interiorComparison E) := by
  let := input.metric.replaceTopology input.topology_eq
  let := D.metric.replaceTopology D.topology_eq
  let := E.metric.replaceTopology E.topology_eq
  intro x y
  let u := D.originalInterior.symm x
  let v := D.originalInterior.symm y
  have hDx : D.inclusion u.val = x.val := by
    rw [D.inclusion_eq u.val, D.originalInterior_eq u]
    exact congrArg Subtype.val (D.originalInterior.apply_symm_apply x)
  have hDy : D.inclusion v.val = y.val := by
    rw [D.inclusion_eq v.val, D.originalInterior_eq v]
    exact congrArg Subtype.val (D.originalInterior.apply_symm_apply y)
  have hEx : E.inclusion u.val = ((D.interiorComparison E) x).val := by
    rw [E.inclusion_eq u.val, E.originalInterior_eq u]
    rfl
  have hEy : E.inclusion v.val = ((D.interiorComparison E) y).val := by
    rw [E.inclusion_eq v.val, E.originalInterior_eq v]
    rfl
  change edist ((D.interiorComparison E) x).val ((D.interiorComparison E) y).val =
    edist x.val y.val
  rw [← hEx, ← hEy, ← hDx, ← hDy]
  exact (E.isometric_original u.val v.val).trans (D.isometric_original u.val v.val).symm

end LowDimensionalTopology.Geometry.Surfaces
