module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimplePrimitiveGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicExistence
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Teichmuller.CircleRepresentativeLoops

/-!
# Simple geodesic representatives in the original full free class

The original embedded circle supplies one hyperbolic covering matrix. Its
axis simplicity and primitivity are proved from that full lifted traversal.
The actual original geodesic uses the same matrix and full translation
period, and the same covering element proves the required free homotopy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Teichmuller

/-- Every essential embedded circle has an actual single-traversal closed
geodesic in its original full free homotopy class on the same surface. -/
theorem simpleClosedGeodesicRepresentatives
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (g : ℕ)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    2 ≤ g → R.HasGenus g → ∀ c : EssentialSimpleCircle X,
      ∃ q : OriginalClosedGeodesic M,
        LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c.val) q.toLoop ∧
          Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
  intro _hg _hgenus c
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hAcov, _hAH, hA, ht, hs, hprim⟩ :=
    exists_hyperbolic_simple_primitive_cover_of_essentialCircle hp c
  obtain ⟨q, hqcov, hqi⟩ :=
    M.exists_original_simple_closed_geodesic_of_simple_primitive_deck hp A hAΓ hA ht hs hprim
  refine ⟨q, ?_, hqi⟩
  exact LiZhongQC.s30a_fh_of_conj hp hAΓ (Γ.one_mem) (κ := 1)
    (fun z => by simp) hAcov hqcov

end LowDimensionalTopology.Geometry.Surfaces
