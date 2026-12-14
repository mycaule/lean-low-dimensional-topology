/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcLifts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicShortArcCombinatorics

/-! Exact geometric output of the finite short-arc selection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}

/-- Two literal geodesic subarcs with common distinct endpoints, short first
arc, and a ceiling-sized intersection set on the second arc. The actual
covering lines and their projected complete traces are retained. -/
structure OriginalGeodesicShortArcPair (α γ : OriginalClosedGeodesic M) (K : ℕ) where
  x : X
  y : X
  P : Path x y
  Q : Path x y
  endpoints_ne : x ≠ y
  P_injective : Function.Injective P
  Q_injective : Function.Injective Q
  separated : ∀ t ∈ Ioo (0 : I) 1, P t ∉ range Q
  L : HalfPlaneLine
  N : HalfPlaneLine
  U : C(I, ℍ)
  V : C(I, ℍ)
  U_lift : ∀ t, M.halfPlaneCover (U t) = P t
  V_lift : ∀ t, M.halfPlaneCover (V t) = Q t
  U_line : ∀ t, U t ∈ L.carrier
  V_line : ∀ t, V t ∈ N.carrier
  L_trace : M.halfPlaneCover '' L.carrier = range α.curve
  N_trace : M.halfPlaneCover '' N.carrier = range γ.curve
  P_trace : range P ⊆ range α.curve
  Q_trace : range Q ⊆ range γ.curve
  U_dist_le : dist (U 0) (U 1) ≤
    2 * (K : ℝ) * α.length.toReal / ((range α.curve ∩ range γ.curve).ncard : ℝ)
  V_dist_le : dist (V 0) (V 1) ≤ γ.length.toReal
  crossings_finite : (range Q ∩ range α.curve).Finite
  crossings_le : (range Q ∩ range α.curve).ncard ≤
    (range α.curve ∩ range γ.curve).ncard ⌈/⌉ K

end LowDimensionalTopology.Geometry.Surfaces
