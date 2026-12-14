module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerForwardUniqueness
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.UniqueMetricLinesOfForwardRigidity

/-!
# The original straight-line geometry of the full-log Teichmüller metric

All three conclusions concern the original actual QC-marked quotient. Complete
lines are built from actual quadratic-differential deformations. Equality
rigidity follows from unique extremal maps and their Beltrami composition law.
No smoothness at the zeros of the differential is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
open LowDimensionalTopology.Unproved.Teichmuller
universe u

/-- Complete straight lines, their uniqueness and the metric betweenness criterion. -/
theorem originalTeichmullerStraightLineGeometry_proved
    {X : Type u} [TopologicalSpace X] (R : Surfaces.ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    OriginalTeichmullerStraightLineGeometry R hg hgenus := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
  have hforward : Auxiliary.ForwardMetricRigidity (TeichSpace X) := by
    intro p q x y hpq hd hx hy
    exact teichmuller_forward_point_unique hg (R.hasSourceGenus hgenus) p q x y hpq hd hx hy
  refine ⟨exists_isometric_teichmullerLine hg (R.hasSourceGenus hgenus), ?_, ?_⟩
  · intro ℓ k hℓ hk p q hpq hpℓ hqℓ hpk hqk
    exact Auxiliary.isometry_ranges_eq_of_forward_rigidity hforward ℓ k hℓ hk p q hpq hpℓ hqℓ hpk hqk
  · intro ℓ hℓ s t q heq
    exact Auxiliary.isometry_betweenness_of_forward_rigidity hforward ℓ hℓ s t q heq

end LowDimensionalTopology.Geometry.Teichmuller
