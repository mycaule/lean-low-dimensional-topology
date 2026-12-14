/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.ClosedClassificationModels
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ComplexHomologicalOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTargetUniverse
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.CellularComplex

/-! # Native genus witnesses for every original closed Riemann surface

The actual canonical complex homological orientation supplies orientability
to the proved topological classification. The resulting actual model
homeomorphism is converted to the native handle model. Arbitrary carrier
universes are retained through the original finite-chart smallness theorem
and an actual Shrink homeomorphism with its pulled-back complex atlas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every original closed Riemann surface on a small carrier has an actual
native handle-model genus; no classification or orientation input is supplied. -/
theorem ClosedRiemannSurface.exists_hasGenus_small
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    ∃ g : ℕ, R.HasGenus g := by
  let := R.compactSpace
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  have hclass := TopologicalSpace.closed_orientable_surface_classification
    (S := X) (E := ℂ) Complex.finrank_real_complex
    ⟨R.toRiemannSurface.complexHomologicalOrientation⟩
  exact exists_hasTopologicalGenus_of_orientable_classification hclass

/-- Every original closed Riemann surface has a native topological genus,
in every original carrier universe. The witness is a genuine homeomorphism
from the unchanged original carrier to its native closed handle model. -/
theorem ClosedRiemannSurface.exists_hasGenus
    {X : Type*} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    ∃ g : ℕ, R.HasGenus g := by
  let : Small.{0} X := R.carrier_small
  let E : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  let S : ClosedRiemannSurface (Shrink.{0} X) := R.pullbackHomeomorph E.symm
  obtain ⟨g, hS⟩ := S.exists_hasGenus_small
  exact ⟨g, ⟨E.trans (Classical.choice hS)⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
