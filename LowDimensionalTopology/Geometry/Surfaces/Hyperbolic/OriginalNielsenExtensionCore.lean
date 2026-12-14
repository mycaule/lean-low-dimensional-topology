module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteAreaGeodesicRegionCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtensionConstruction

/-!
# The actual original surface is the core of its supplied Nielsen extension

The proved finite-area region identity supplies the existing image theorem
for each given original extension. Extension existence remains separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
variable {input : OriginalBorderedHyperbolicInput U A}
variable {RY : RiemannSurface Y} {M : HyperbolicSurfaceModel RY}

/-- The unchanged original inclusion has image equal to the actual closed
core of the supplied extension, with no additional core-identity premise. -/
theorem OriginalNielsenExtension.image_eq_modelConvexCore
    (D : OriginalNielsenExtension input M) :
    Set.range D.inclusion = originalModelConvexCore M D.non_elementary :=
  originalNielsenExtension_image_eq_modelConvexCore originalFiniteAreaGeodesicRegionCore D

end LowDimensionalTopology.Geometry.Surfaces
