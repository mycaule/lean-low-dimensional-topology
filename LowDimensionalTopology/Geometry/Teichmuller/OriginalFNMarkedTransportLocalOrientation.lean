/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportDegree
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.HomeomorphLocalOrientation

/-! The actual marked FN transport preserves each actual local homological
orientation when the target orientation is read through its given marking.
These are pullback equalities on local generators, not merely equal numerical
degrees. Neither the transport map nor its intrinsic maps are assumed smooth.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary.Topology

namespace OriginalFNMarkedTransport

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- The actual relative map preserves every specified original homological
orientation at every original point. -/
theorem relativeMap_preserves_homologicalOrientation (t : OriginalFNMarkedTransport D₀ m D)
    (o : let := R.t2Space
         let := R.toRiemannAtlas.toChartedSpace
         TauCeti.HomologicalOrientation X ℂ 2) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    o.comap (t.map.trans m.marking.toHomeomorph.symm).isOpenEmbedding = o := by
  let := R.t2Space
  let := R.compactSpace
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  have hd : o.degree o Complex.finrank_real_complex
      (ContinuousMap.ofClass (t.map.trans m.marking.toHomeomorph.symm)) = 1 := by
    simpa only [TauCeti.HomologicalOrientation.coe_homeomorphOrientationHom_apply, Units.val_one]
      using congrArg (fun u : ℤˣ => (u : ℤ)) (t.relativeMap_orientation_character_eq_one o)
  exact homologicalOrientation_comap_eq_of_degree_one o Complex.finrank_real_complex
    (t.map.trans m.marking.toHomeomorph.symm) hd

/-- Read the original orientation on the target by the actual marking.
Pulling it back by the actual transport recovers precisely the original
orientation, without a smoothness or chart-positivity input for `t.map`. -/
theorem map_comap_marking_homologicalOrientation (t : OriginalFNMarkedTransport D₀ m D)
    (o : let := R.t2Space
         let := R.toRiemannAtlas.toChartedSpace
         TauCeti.HomologicalOrientation X ℂ 2) :
    let := R.t2Space
    let := m.surface.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    (o.comap m.marking.toHomeomorph.symm.isOpenEmbedding).comap t.map.isOpenEmbedding = o := by
  let := R.t2Space
  let := m.surface.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  change (o.comap m.marking.toHomeomorph.symm.isOpenEmbedding).comap t.map.isOpenEmbedding = o
  rw [TauCeti.HomologicalOrientation.comap_comap]
  exact t.relativeMap_preserves_homologicalOrientation o

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
