/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportLocalOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SmoothComplexOrientationTransport

/-! The same actual topological map in every original marked FN transport
preserves the canonical complex homological orientation at every point.
The orientation is constructed from the original atlases, and positivity
of the actual smooth marking is transferred by the given marked homotopy.
No differentiability of the topological transport map is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

namespace OriginalFNMarkedTransport

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- Actual marked transports preserve the automatically constructed
complex orientation, on the same original carriers and the same map. -/
theorem comap_complexHomologicalOrientation (t : OriginalFNMarkedTransport D₀ m D) :
    let := R.t2Space
    let := m.surface.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    m.surface.toRiemannSurface.complexHomologicalOrientation.comap t.map.isOpenEmbedding =
      R.toRiemannSurface.complexHomologicalOrientation := by
  let := R.t2Space
  let := m.surface.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  have hm := SmoothSurfaceEquiv.comap_complexHomologicalOrientation
    m.marking m.orientation_preserving
  have hp := congrArg (fun o : HomologicalOrientation X ℂ 2 =>
    o.comap m.marking.toHomeomorph.symm.isOpenEmbedding) hm
  rw [HomologicalOrientation.comap_symm_comap] at hp
  change m.surface.toRiemannSurface.complexHomologicalOrientation.comap t.map.isOpenEmbedding = _
  rw [hp]
  exact t.map_comap_marking_homologicalOrientation R.toRiemannSurface.complexHomologicalOrientation

/-- Pointwise preservation of the actual standard complex local homology
generator by the actual transport homeomorphism. -/
theorem localOrientationEquiv_complexHomologicalOrientation
    (t : OriginalFNMarkedTransport D₀ m D) (x : X) :
    let := R.t2Space
    let := m.surface.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    t.map.isOpenEmbedding.localOrientationEquiv x 2
      (R.toRiemannSurface.complexHomologicalOrientation x) =
        m.surface.toRiemannSurface.complexHomologicalOrientation (t.map x) := by
  let := R.t2Space
  let := m.surface.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  rw [← t.comap_complexHomologicalOrientation]
  exact HomologicalOrientation.localOrientationEquiv_comap_apply _ _ _

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
