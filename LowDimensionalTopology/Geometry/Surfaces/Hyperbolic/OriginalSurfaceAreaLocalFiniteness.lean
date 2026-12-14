module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.QuotientMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HyperbolicPairOfPants
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! The original hyperbolic area measure is locally finite. Each genuine
quotient coordinate patch is shrunk inside a bounded native hyperbolic ball,
whose actual density area is finite. Thus compact original regions, including
the closure of an original hyperbolic pair of pants, have finite area. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

/-- Actual original area is finite in a genuine open neighborhood of every point. -/
theorem HyperbolicSurfaceModel.exists_open_finite_area (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ M.areaMeasure U < ⊤ := by
  let := discHyperbolicMetric
  obtain ⟨P, hx⟩ := discQuotientAreaPatch_cover M.invariant M.discontinuous M.no_elliptic (M.homeomorph x)
  let c : Complex.UnitDisc := P.lift ⟨M.homeomorph x, hx⟩
  let S : Set P.carrier := P.lift ⁻¹' Metric.ball c 1
  let U : Set X := M.homeomorph ⁻¹' ((Subtype.val : P.carrier → _) '' S)
  have hS : IsOpen S := Metric.isOpen_ball.preimage P.continuous_lift
  have hU : IsOpen U :=
    (P.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hS).preimage M.homeomorph.continuous
  have hxU : x ∈ U :=
    ⟨⟨M.homeomorph x, hx⟩, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1), rfl⟩
  have himage : M.homeomorph '' U = (Subtype.val : P.carrier → _) '' S :=
    M.homeomorph.image_preimage _
  have hsub : M.homeomorph '' U ⊆ P.carrier := by
    rw [himage]
    rintro _ ⟨u, _hu, rfl⟩
    exact u.property
  have harea : M.areaMeasure U = discHyperbolicArea (P.lift '' S) := by
    rw [M.areaMeasure_apply_patch P U hU.measurableSet hsub, himage,
      Set.preimage_image_eq _ Subtype.val_injective]
  have hbound : discHyperbolicArea (P.lift '' S) ≤
      discHyperbolicArea {w : Complex.UnitDisc | discPathDist c w ≤ 1} := by
    apply measure_mono
    apply image_mono
    rintro w ⟨u, hu, rfl⟩
    have h : dist (P.lift u) c < 1 := hu
    change discPathDist c (P.lift u) ≤ 1
    rw [← discHyperbolicMetric_distance c (P.lift u), dist_comm]
    exact h.le
  refine ⟨U, hU, hxU, ?_⟩
  rw [harea]
  apply hbound.trans_lt
  rw [discHyperbolicArea_closedBall c 1 (by norm_num)]
  exact ENNReal.ofReal_lt_top

/-- Local finiteness refers to the original density-defined quotient measure. -/
theorem HyperbolicSurfaceModel.areaMeasure_isLocallyFinite : IsLocallyFiniteMeasure M.areaMeasure := by
  constructor
  intro x
  obtain ⟨U, hU, hxU, hfinite⟩ := M.exists_open_finite_area x
  exact ⟨U, hU.mem_nhds hxU, hfinite⟩

/-- Every actual compact subset of the original surface has finite original area. -/
theorem HyperbolicSurfaceModel.areaMeasure_compact_lt_top {K : Set X} (hK : IsCompact K) :
    M.areaMeasure K < ⊤ := by
  let := M.areaMeasure_isLocallyFinite
  exact hK.measure_lt_top

/-- The original pants interior and its actual ambient compact closure both
have finite original hyperbolic area. -/
theorem IsHyperbolicPairOfPants.areaMeasure_lt_top {P : Set X}
    (hP : IsHyperbolicPairOfPants M P) :
    M.areaMeasure P < ⊤ ∧ M.areaMeasure (closure P) < ⊤ := by
  have h := M.areaMeasure_compact_lt_top hP.2.1
  exact ⟨(measure_mono subset_closure).trans_lt h, h⟩

end LowDimensionalTopology.Geometry.Surfaces
