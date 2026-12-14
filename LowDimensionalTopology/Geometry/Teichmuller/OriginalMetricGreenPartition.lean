module

public import LowDimensionalTopology.Geometry.Teichmuller.AtlasMetricPartition
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Closed
public import Mathlib.Topology.Compactness.LocallyFinite

/-!
# A finite original-chart partition for the closed-surface Green identity

Compactness turns the already constructed locally finite smooth partition
into one finite family. The original preferred chart sources are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen

open Surfaces AtlasMetricConstruction
universe u

/-- Finitely many of the existing original-chart weights sum to one everywhere. -/
theorem exists_finite_chart_partition {X : Type u} [TopologicalSpace X]
    (R : ClosedRiemannSurface X) :
    let := R.toRiemannAtlas.toChartedSpace
    ∃ (ρ : Partition R.toRiemannSurface) (s : Finset X),
      Subordinate R.toRiemannSurface ρ ∧
      (∀ i : X, i ∉ s → ∀ x : X, ρ i x = 0) ∧
      (∀ x : X, ∑ i ∈ s, ρ i x = 1) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  obtain ⟨ρ, hρ⟩ := exists_partition R.toRiemannSurface
  have hf : {i : X | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  let s := hf.toFinset
  have hz (i : X) (hi : i ∉ s) (x : X) : ρ i x = 0 := by
    by_contra hx
    exact hi (hf.mem_toFinset.mpr ⟨x, hx⟩)
  refine ⟨ρ, s, hρ, hz, ?_⟩
  intro x
  rw [← ρ.sum_eq_one (mem_univ x)]
  exact (finsum_eq_sum_of_support_subset (fun i : X => ρ i x) fun i hi => by
    exact hf.mem_toFinset.mpr ⟨x, hi⟩).symm

end LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreen
