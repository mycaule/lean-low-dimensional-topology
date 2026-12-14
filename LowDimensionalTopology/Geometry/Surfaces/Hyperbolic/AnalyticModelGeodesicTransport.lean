/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticModelTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectedSeams
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Reuse the actual whole-cover isometry theorem for the analytic image
model in the destination's original atlas, retaining the same entire clock. -/
theorem IsOriginalLocallyMinimizingArc.mapAnalyticHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    {α : ℝ → X} (hα : IsOriginalLocallyMinimizingArc M α) :
    IsOriginalLocallyMinimizingArc (M.mapAnalyticHomeomorph e he) (e ∘ α) :=
  hα.map_covering_isometry e (IsometryEquiv.refl ℍ) (fun _ => rfl)

/-- The same original finite embedded geodesic arc maps into the analytic
image model with its given parameter and true extensions at both endpoints. -/
theorem IsOriginalGeodesicArc.mapAnalyticHomeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} (e : X ≃ₜ Y)
    (he : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas e)
    {c : I → X} (hc : IsOriginalGeodesicArc M c) :
    IsOriginalGeodesicArc (M.mapAnalyticHomeomorph e he) (e ∘ c) :=
  hc.map_covering_isometry e (IsometryEquiv.refl ℍ) (fun _ => rfl)

end LowDimensionalTopology.Geometry.Surfaces
