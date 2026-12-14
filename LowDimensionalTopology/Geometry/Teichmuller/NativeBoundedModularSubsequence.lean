module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerQCProper
public import LowDimensionalTopology.Geometry.Teichmuller.MappingClassGroup
public import Mathlib.Topology.Sequences

/-!
# A bounded sequence after original mapping classes has a convergent subsequence

The actual mapping classes are supplied, together with a uniform bound for
their images of the same original sequence in the full-log QC metric.
Compactness of the corresponding metric ball gives a strictly indexed
convergent subsequence, retaining exactly those mapping classes.

This supplies the sequential-compactness conclusion once bounded adjustments
are known. Uniform thickness is not asserted to supply such adjustments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

/-- Uniform boundedness after the given actual mapping classes yields a
convergent strict subsequence, using those same classes at its selected indices. -/
theorem exists_tendsto_subseq_of_bounded_modular_adjustments
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (points : ℕ → TeichmullerSpace.{0, 0} R) (χ : ℕ → MappingClassGroup R)
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ)
    (hbound : ∀ n, fromQCDistance R a (χ n • points n) ≤ r) :
    letI : MetricSpace (TeichmullerSpace.{0, 0} R) :=
      fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : TeichmullerSpace.{0, 0} R,
      Tendsto (fun n => χ (σ n) • points (σ n)) atTop (𝓝 q) := by
  let mT := fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : ProperSpace (TeichmullerSpace.{0, 0} R) := qcMetricSpace_proper R hg hgenus
  have hmem (n : ℕ) : χ n • points n ∈ closedBall a r := by
    apply mem_closedBall.mpr
    rw [dist_comm]
    exact hbound n
  obtain ⟨q, _hq, σ, hσ, hlim⟩ := (isCompact_closedBall a r).tendsto_subseq hmem
  exact ⟨σ, hσ, q, hlim⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
