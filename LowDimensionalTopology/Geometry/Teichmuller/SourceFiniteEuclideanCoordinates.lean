module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerL1Parameters

/-! Finite real coordinates for the original full-QC marked quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The finite coordinates are continuous for the actual full-log source metric.
The source and native marking quotients are identified by their actual isometry. -/
theorem exists_sourceFiniteEuclideanCoordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    ∃ e : TeichSpace X → (Fin (6 * g - 6) → ℝ), Continuous e ∧ Function.Injective e := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  let mT := TeichmullerSpace.qcMetricSpace R hg hR
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let E : TeichmullerSpace.{0, 0} R ≃ᵢ TeichSpace X :=
    { TeichmullerSpace.qcEquiv R hg hR with
      isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl) }
  obtain ⟨H⟩ := (TeichmullerSpace.l1ParameterMap_homeomorphism R hg hR).2
  let J := E.symm.toHomeomorph.trans
    (H.trans (EuclideanSpace.equiv (Fin (6 * g - 6)) ℝ).toHomeomorph)
  exact ⟨J, J.continuous, J.injective⟩

end LowDimensionalTopology.Geometry.Teichmuller
