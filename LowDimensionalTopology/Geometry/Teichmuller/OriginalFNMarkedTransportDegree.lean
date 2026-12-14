/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.Defs

/-! The actual map of a marked FN transport has the same homological
orientation as its given smooth marking. The relative self-homeomorphism
is genuinely homotopic to the identity, so its orientation character is one
for every specified homological orientation of the original complex surface.
No differentiability of the transport map or its closed-kernel maps is claimed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

namespace OriginalFNMarkedTransport

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- Compare the actual transport homeomorphism with its actual smooth
marking. Composing the given marked homotopy with the inverse marking
produces an identity homotopy on the original carrier. -/
theorem relativeMap_homotopic_id (t : OriginalFNMarkedTransport D₀ m D) :
    (ContinuousMap.id X).Homotopic
      (ContinuousMap.ofClass (t.map.trans m.marking.toHomeomorph.symm)) := by
  have H := (ContinuousMap.Homotopic.refl
    (ContinuousMap.ofClass m.marking.toHomeomorph.symm)).comp t.marking_homotopy.symm
  have hid : (ContinuousMap.ofClass m.marking.toHomeomorph.symm).comp m.markingMap =
      ContinuousMap.id X := by
    ext x
    exact m.marking.toHomeomorph.symm_apply_apply x
  rw [hid] at H
  exact H

/-- The relative actual transport map has positive homological degree.
The orientation is explicit; this statement does not identify homological
degree with a chart winding or assert a Jacobian for a topological map. -/
theorem relativeMap_orientation_character_eq_one (t : OriginalFNMarkedTransport D₀ m D)
    (o : let := R.t2Space
         let := R.toRiemannAtlas.toChartedSpace
         TauCeti.HomologicalOrientation X ℂ 2) :
    let := R.t2Space
    let := R.compactSpace
    let := R.connectedSpace
    let := R.toRiemannAtlas.toChartedSpace
    o.homeomorphOrientationHom Complex.finrank_real_complex
      (t.map.trans m.marking.toHomeomorph.symm) = 1 := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  exact o.homeomorphOrientationHom_eq_one_of_homotopic_id Complex.finrank_real_complex
    t.relativeMap_homotopic_id

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
