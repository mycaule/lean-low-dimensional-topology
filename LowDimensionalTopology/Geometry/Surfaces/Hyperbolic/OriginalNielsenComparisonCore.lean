module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenCoreComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenComparisonUniqueness

/-!
# A supplied whole comparison agrees with the canonical core comparison

The proved original region-to-core identity removes the core hypothesis
from the existing unique-comparison conclusion. A comparison of the entire
extension surfaces is still supplied. Its restriction to the actual closed
cores is the canonical comparison through the unchanged original inclusion.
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
variable {D : OriginalNielsenExtension input M} {E : OriginalNielsenExtension input N}

/-- The full old core-comparison conclusion now uses the proved original
core theorem. The supplied whole-surface comparison remains an input. -/
theorem OriginalNielsenExtensionComparison.existsUnique_actual_core_comparison
    {J : Y ≃ₜ Z} (hJ : OriginalNielsenExtensionComparison D E J) :
    ∃! K : Y ≃ₜ Z, OriginalNielsenExtensionComparison D E K ∧
      K '' originalModelConvexCore M D.non_elementary =
        originalModelConvexCore N E.non_elementary :=
  OriginalNielsenExtensionComparison.existsUnique_core_comparison
    originalFiniteAreaGeodesicRegionCore hJ

/-- Every supplied whole-surface comparison agrees pointwise on the actual
core with the canonical comparison induced by the original inclusion. -/
theorem OriginalNielsenExtensionComparison.coreComparison_coe
    {J : Y ≃ₜ Z} (hJ : OriginalNielsenExtensionComparison D E J)
    (x : originalModelConvexCore M D.non_elementary) :
    J x.val = (D.coreComparison E x).val := by
  obtain ⟨s, rfl⟩ := D.coreHomeomorph.surjective x
  rw [D.coreHomeomorph_coe, D.coreComparison_original]
  exact hJ.2.2.2 s

/-- Any homeomorphic restriction of the supplied whole-surface comparison
to the actual closed cores is the canonical core comparison. -/
theorem OriginalNielsenExtensionComparison.eq_coreComparison
    {J : Y ≃ₜ Z} (hJ : OriginalNielsenExtensionComparison D E J)
    {K : originalModelConvexCore M D.non_elementary ≃ₜ
      originalModelConvexCore N E.non_elementary}
    (hK : ∀ x, (K x).val = J x.val) : K = D.coreComparison E := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  exact (hK x).trans (hJ.coreComparison_coe x)

end LowDimensionalTopology.Geometry.Surfaces
