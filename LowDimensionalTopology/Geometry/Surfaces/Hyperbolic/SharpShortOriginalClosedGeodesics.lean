module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortOriginalClosedGeodesics
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Order.Bounds.Basic

/-!
# The full sharp short-geodesic cutoff, conditional on a geometric witness

The strict disjointness bound is already proved. A fixed actual intersecting
simple pair at the critical length rules out every larger universal cutoff.
-/

@[expose] public section
noncomputable section
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A universal strict cutoff for distinct simple original geodesic images,
using the actual single-traversal period maps on whole-disc-quotient surfaces. -/
def IsUniversalSimpleGeodesicCutoff (δ : ℝ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (R : RiemannSurface X) (M : HyperbolicSurfaceModel R)
    (q r : OriginalClosedGeodesic M),
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
    Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
    range q.curve ≠ range r.curve →
    q.length.toReal < δ → r.length.toReal < δ → Disjoint (range q.curve) (range r.curve)

end LowDimensionalTopology.Geometry.Surfaces
