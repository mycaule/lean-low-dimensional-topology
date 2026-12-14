module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalConstructedNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionCore

/-! The original existence and unique-core comparison theorem now consumes
the proved constructions, without an existence or core-identity premise. -/

public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every given original bordered input has an actual Nielsen extension
whose core is precisely that same original surface. It has a unique
analytic isometry over every original point to any other such extension,
and this map carries the entire actual core onto the other core. -/
theorem original_exists_nielsen_extension_with_unique_core_comparison_proved
    {S : Type} [tS : TopologicalSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    (input : OriginalBorderedHyperbolicInput U A) :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      letI := tY
      ∃ (RY : RiemannSurface Y) (M : HyperbolicSurfaceModel RY)
        (D : OriginalNielsenExtension input M),
        Set.range D.inclusion = originalModelConvexCore M D.non_elementary ∧
        ∀ (Z : Type) (tZ : TopologicalSpace Z),
          letI := tZ
          ∀ (RZ : RiemannSurface Z) (N : HyperbolicSurfaceModel RZ)
            (E : OriginalNielsenExtension input N),
            ∃! J : Y ≃ₜ Z,
              OriginalNielsenExtensionComparison D E J ∧
              J '' originalModelConvexCore M D.non_elementary =
                originalModelConvexCore N E.non_elementary :=
  original_exists_nielsen_extension_with_unique_core_comparison
    originalBorderedNielsenExtensionExistence originalFiniteAreaGeodesicRegionCore input

end LowDimensionalTopology.Geometry.Surfaces
