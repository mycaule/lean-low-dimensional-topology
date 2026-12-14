module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerL1RadialDistance
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compact closed balls for the original full-log Teichmüller metric

The actual radial distance formula bounds the original L1 parameter norm by
`(exp r - 1) / (exp r + 1) < 1` on a metric ball of radius `r`. Finite
dimensionality makes the corresponding L1 closed ball compact. The existing
parameter homeomorphism transfers that compactness to the original marked
quotient, and Mathlib's fixed-center closed-ball criterion gives properness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

universe u

/-- The unchanged original full-log QC metric is proper: every metric closed
ball is compact. The norm used in the proof is the literal original L1 norm. -/
theorem qcMetricSpace_proper
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    letI := qcMetricSpace R hg hgenus
    ProperSpace (TeichmullerSpace.{u, u} R) := by
  let mT := qcMetricSpace R hg hgenus
  let : MetricSpace (TeichmullerSpace.{u, u} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{u, u} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let Q := HolomorphicQuadraticDifferential R.toRiemannAtlas
  let G := QuadraticL1.normedAddCommGroup R
  let : NormedAddCommGroup Q := G
  let : MetricSpace Q := G.toMetricSpace
  let : UniformSpace Q := G.toMetricSpace.toUniformSpace
  let : TopologicalSpace Q := G.toMetricSpace.toUniformSpace.toTopologicalSpace
  let : NormedSpace ℂ Q := QuadraticL1.normedSpace R
  let : FiniteDimensional ℂ Q := R.finiteDimensional_holomorphicQuadraticDifferential
  let : ProperSpace Q := FiniteDimensional.proper ℂ Q
  let mQ := QuadraticL1.unitBallMetricSpace R
  let : MetricSpace ↥(QuadraticL1.openUnitBall R) := mQ
  let : TopologicalSpace ↥(QuadraticL1.openUnitBall R) :=
    mQ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let E : ↥(QuadraticL1.openUnitBall R) ≃ₜ TeichmullerSpace.{u, u} R :=
    ((l1ParameterMap_homeomorphism R hg hgenus).1).homeomorph
      (l1ParameterMap R hg hgenus)
  have hcompact (r : ℝ) : IsCompact (closedBall (basePoint R) r) := by
    let c := (Real.exp r - 1) / (Real.exp r + 1)
    have hden : 0 < Real.exp r + 1 := by positivity
    have hc : c < 1 := by
      dsimp only [c]
      exact (div_lt_one hden).2 (by linarith)
    let K : Set ↥(QuadraticL1.openUnitBall R) :=
      Subtype.val ⁻¹' closedBall (0 : Q) c
    have hsub : closedBall (0 : Q) c ⊆
        range (Subtype.val : ↥(QuadraticL1.openUnitBall R) → Q) := by
      intro q hq
      have hn : ‖q‖ ≤ c := by simpa only [mem_closedBall, dist_zero_right] using hq
      refine ⟨⟨q, ?_⟩, rfl⟩
      apply (QuadraticL1.mem_openUnitBall R q).mpr
      exact hn.trans_lt hc
    have hval : IsInducing (Subtype.val : ↥(QuadraticL1.openUnitBall R) → Q) :=
      IsEmbedding.subtypeVal.isInducing
    have hK : IsCompact K :=
      hval.isCompact_preimage' (isCompact_closedBall (0 : Q) c) hsub
    apply (hK.image E.continuous).of_isClosed_subset isClosed_closedBall
    intro t ht
    obtain ⟨q, rfl⟩ := E.surjective t
    have hd : dist (basePoint R) (E q) =
        Real.log ((1 + QuadraticL1.bookNorm R q.val) /
          (1 - QuadraticL1.bookNorm R q.val)) := by
      change fromQCDistance R (basePoint R) (l1ParameterMap R hg hgenus q) = _
      exact l1ParameterMap_distance_basePoint R hg hgenus q
    have hlog : Real.log ((1 + QuadraticL1.bookNorm R q.val) /
        (1 - QuadraticL1.bookNorm R q.val)) ≤ r := by
      rw [← hd]
      simpa only [dist_comm] using (mem_closedBall.mp ht)
    have hk0 : 0 ≤ QuadraticL1.bookNorm R q.val := norm_nonneg q.val
    have hk1 : QuadraticL1.bookNorm R q.val < 1 :=
      (QuadraticL1.mem_openUnitBall R q.val).mp q.property
    have hratio : 0 < (1 + QuadraticL1.bookNorm R q.val) /
        (1 - QuadraticL1.bookNorm R q.val) :=
      div_pos (by linarith) (sub_pos.mpr hk1)
    have hcross := (div_le_iff₀ (sub_pos.mpr hk1)).mp
      ((Real.log_le_iff_le_exp hratio).mp hlog)
    have hnorm : QuadraticL1.bookNorm R q.val ≤ c := by
      dsimp only [c]
      apply (le_div_iff₀ hden).mpr
      nlinarith [hcross]
    refine ⟨q, ?_, rfl⟩
    change dist q.val (0 : Q) ≤ c
    rw [dist_zero_right]
    have hnorm_eq : ‖(q.val : Q)‖ = QuadraticL1.bookNorm R q.val :=
      QuadraticL1.norm_eq_bookNorm R q.val
    exact hnorm_eq.trans_le hnorm
  exact ProperSpace.of_seq_closedBall
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
    (Filter.Eventually.of_forall hcompact)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
