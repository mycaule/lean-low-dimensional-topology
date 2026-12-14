module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenInteriorMap

/-!
# The canonical analytic interior map preserves the actual extension metrics

The existing `OriginalNielsenExtension.interiorComparison_isometry` interface
is publicly re-exported from the independent lower-level map module. Its full
name, actual metric instances and original topologies are unchanged. This
separates the given-interior correspondence from extension construction.
-/

public section
