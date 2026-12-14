module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingComplement
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConvexLiftEssentialCircle

/-! Actual lifted filling chambers have no nontrivial covering identifications. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The actual original covering is injective on every convex chamber of
a geodesic cut whose complement contains no essential embedded circle. -/
theorem HyperbolicSurfaceModel.injOn_filling_lift_component
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ (⋃₀ L)ᶜ)
    (z : M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ) :
    InjOn M.halfPlaneCover
      (connectedComponentIn (M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ) z.val) := by
  apply M.injOn_convex_lift_of_no_essential_circle _
    (M.halfPlane_geodesicCut_component_hConvex L hgeo z)
  intro c hc
  apply hno c
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hc hx
  exact connectedComponentIn_subset (M.halfPlaneCover ⁻¹' (⋃₀ L)ᶜ) z.val hu

end LowDimensionalTopology.Geometry.Surfaces
