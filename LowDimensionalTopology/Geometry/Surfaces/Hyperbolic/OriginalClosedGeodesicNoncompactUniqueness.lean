module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness

/-!
# Original geodesic trace uniqueness on noncompact surfaces

The original geodesic itself now supplies a true hyperbolic full-period
covering matrix. The existing actual projected-arc trace theorem therefore
aligns two freely homotopic geodesics without compactness of the whole
surface or a separate nontriviality certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Actual closed geodesics in the same full free class have the same trace,
including on noncompact surfaces. The given geodesic itself supplies the
actual hyperbolic full-period matrix, rather than compactness of X. -/
theorem OriginalClosedGeodesic.trace_eq_of_freelyHomotopic_general
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hfree : LiZhongQC.FreelyHomotopic q.toLoop r.toLoop) : range q.curve = range r.curve := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  have hq := projected_arc_trace_eq_source_axis M hp A hAΓ hA ht q.toLoop hcov q
    (LiZhongQC.s30b_fh_of_eq (fun _ => rfl))
  have hr := projected_arc_trace_eq_source_axis M hp A hAΓ hA ht q.toLoop hcov r hfree
  exact hq.trans hr.symm

end LowDimensionalTopology.Geometry.Surfaces
