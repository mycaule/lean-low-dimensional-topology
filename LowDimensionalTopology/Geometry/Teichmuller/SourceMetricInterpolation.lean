/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ProperUniqueMetricInterpolation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTeichmullerStraightLineGeometryProof
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerQCProper
public import LowDimensionalTopology.Geometry.Teichmuller.SourceQCModularAction

/-! The original full-log QC marked quotient has a jointly continuous
metric interpolation, preserved by every actual modular transformation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Auxiliary

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)

/-- Compact balls on the unchanged original source quotient. -/
theorem sourceQCMetric_proper :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    ProperSpace (TeichSpace X) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  let mT := TeichmullerSpace.qcMetricSpace R hg hR
  let : TopologicalSpace (TeichmullerSpace.{u, u} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MetricSpace (TeichmullerSpace.{u, u} R) := mT
  let : ProperSpace (TeichmullerSpace.{u, u} R) :=
    TeichmullerSpace.qcMetricSpace_proper R hg hR
  let E : TeichmullerSpace.{u, u} R ≃ᵢ TeichSpace X :=
    { TeichmullerSpace.qcEquiv R hg hR with
      isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl) }
  constructor
  intro x r
  have he : E '' closedBall (E.symm x) r = closedBall x r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_closedBall, ← E.dist_eq, E.apply_symm_apply] using hy
    · intro hz
      refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
      simpa only [mem_closedBall, E.symm.dist_eq] using hz
  rw [← he]
  exact (isCompact_closedBall (E.symm x) r).image E.continuous

/-- The actual Teichmuller distance has exactly one point with each pair
of prescribed endpoint distances. -/
theorem source_uniqueMetricInterpolation :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    UniqueMetricInterpolation (TeichSpace X) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  dsimp only
  intro p q t
  by_cases hpq : p = q
  · subst q
    refine ⟨p, ?_, ?_⟩
    · simp [MetricInterpolationPoint]
    · intro z hz
      exact (dist_eq_zero.mp (by simpa using hz.1)).symm
  obtain ⟨L, hL, hL0, hLd⟩ :=
    (originalTeichmullerStraightLineGeometry_proved R hg hR).1 p q hpq
  let z := L ((t : ℝ) * dist p q)
  have hz : MetricInterpolationPoint p q z t := by
    constructor
    · rw [← hL0, show z = L ((t : ℝ) * dist p q) from rfl, hL.dist_eq, Real.dist_eq]
      rw [hL0]
      have ht : 0 ≤ (t : ℝ) * dist p q := mul_nonneg t.property.1 dist_nonneg
      simp only [zero_sub, abs_neg, abs_of_nonneg ht]
    · rw [← hLd, show z = L ((t : ℝ) * dist p q) from rfl, hL.dist_eq, Real.dist_eq]
      rw [hLd]
      rw [abs_of_nonpos (by nlinarith [t.property.2, dist_nonneg (x := p) (y := q)])]
      ring
  refine ⟨z, hz, ?_⟩
  intro w hw
  apply teichmuller_forward_point_unique hg (R.hasSourceGenus hR) p q w z hpq
  · exact hw.1.trans hz.1.symm
  · left
    change dist p w + dist w q = dist p q
    rw [hw.1, hw.2]
    ring
  · left
    change dist p z + dist z q = dist p q
    rw [hz.1, hz.2]
    ring

/-- The canonical jointly continuous interpolation in the original source
QC metric topology. -/
def sourceMetricInterpolation :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    ContinuousInterpolation (TeichSpace X) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  let := sourceQCMetric_proper R hg hR
  exact (source_uniqueMetricInterpolation R hg hR).interpolation

end LowDimensionalTopology.Geometry.Teichmuller
