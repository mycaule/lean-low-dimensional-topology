/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ClosedModels
public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteSmoothDiskNeighborhoods
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.InvarianceOfDomain

/-! Genuine closed-disc charts from original topological genus. The actual
compact complex model of each genus is transported through the same handle
homeomorphism; no extra chart hypothesis is supplied on the capped surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

private def complexBallGraphMinorDisc :
    ↥(Metric.ball (0 : ℂ) 1) ≃ₜ OpenUnitDisc where
  toFun z := ⟨complexPlane z.val, by
    simpa only [OpenUnitDisc, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using z.property⟩
  invFun z := ⟨complexPlane.symm z.val, by
    simpa only [OpenUnitDisc, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using z.property⟩
  left_inv z := Subtype.ext (complexPlane.symm_apply_apply z.val)
  right_inv z := Subtype.ext (complexPlane.apply_symm_apply z.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Original complex charts give the closed-surface predicate. -/
theorem ClosedRiemannSurface.graphMinorClosedSurface
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    GraphMinor.Surface.IsClosedSurface X := by
  refine ⟨R.compactSpace, R.t2Space, ?_⟩
  intro x
  obtain ⟨d, hdx, _⟩ := R.toRiemannSurface.exists_smoothDiskNeighborhood_subset x univ
    (Filter.univ_mem : univ ∈ nhds x)
  have hsource : ball (0 : ℂ) 1 ⊆ d.chart.source :=
    ball_subset_closedBall.trans d.closedBall_subset_source
  let E : ↥(ball (0 : ℂ) 1) ≃ₜ d.openDisk :=
    d.chart.homeomorphOfImageSubsetSource hsource rfl
  refine ⟨d.openDisk, d.chart.isOpen_image_of_subset_source isOpen_ball hsource, ?_,
    ⟨E.symm.trans complexBallGraphMinorDisc⟩⟩
  exact ⟨0, mem_ball_self zero_lt_one, hdx⟩

/-- The same given genus carrier has actual closed-surface charts. -/
theorem HasTopologicalGenus.graphMinorClosedSurface
    {X : Type} [TopologicalSpace X] {g : ℕ} (hgenus : HasTopologicalGenus X g) :
    GraphMinor.Surface.IsClosedSurface X := by
  let R := closedRiemannSurfaceOfGenus g
  let := R.compactSpace
  let := R.t2Space
  let E : X ≃ₜ GenusSurfaceCarrier g :=
    (Classical.choice hgenus).trans (genusSurfaceHomeomorph g).symm
  have hS := R.graphMinorClosedSurface
  refine ⟨E.symm.compactSpace, E.symm.t2Space, ?_⟩
  intro x
  exact (isInteriorPoint_homeomorph_iff E x).mp (hS.2.2 (E x))

end LowDimensionalTopology.Geometry.Surfaces
