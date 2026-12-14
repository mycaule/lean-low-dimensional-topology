module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrumQCDistortion
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopologyKnownGenus
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The original marked length spectrum is continuous without chosen models

Wolpert's distortion bound makes the logarithm of each actual positive
length coordinate 1-Lipschitz for the original full-log QC metric. Taking
the exponential recovers that same positive coordinate. The known reference
genus identifies this metric topology with the original coefficient quotient
topology, giving continuity of the whole original positive spectrum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The logarithm of each actual marked length is 1-Lipschitz for the
original full-log QC metric, with its original free-class index fixed. -/
theorem markedLengthSpectrum_log_lipschitz
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (c : EssentialSimpleFreeClass X) :
    letI : MetricSpace (TeichmullerSpace.{0, 0} R) :=
      TeichmullerSpace.qcMetricSpace R hg hgenus
    LipschitzWith 1 (fun a : TeichmullerSpace.{0, 0} R =>
      Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ)) := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) :=
    TeichmullerSpace.qcMetricSpace R hg hgenus
  have hbound (a b : TeichmullerSpace.{0, 0} R) :
      Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ) -
        Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ) ≤
          TeichmullerSpace.fromQCDistance R a b := by
    have hlog := Real.log_le_log
      (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c).property
      (markedLengthSpectrum_le_exp_distance_mul R hg hgenus a b c)
    rw [Real.log_mul (Real.exp_ne_zero _)
      (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c).property.ne',
      Real.log_exp] at hlog
    linarith
  apply lipschitzWith_iff_dist_le_mul.2
  intro a b
  have hsymm : TeichmullerSpace.fromQCDistance R b a =
      TeichmullerSpace.fromQCDistance R a b := dist_comm b a
  have hdist : |Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ) -
      Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ)| ≤
        TeichmullerSpace.fromQCDistance R a b := by
    apply abs_le.mpr
    constructor
    · linarith [hbound a b]
    · simpa only [hsymm] using hbound b a
  have hnative : dist a b = TeichmullerSpace.fromQCDistance R a b :=
    TeichmullerSpace.qcMetricSpace_dist R hg hgenus a b
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    hdist.trans_eq hnative.symm

/-- The whole actual positive marked spectrum is continuous on the original
coefficient quotient. The given reference genus supplies the topology
comparison; no availability of prescribed canonical models is required. -/
theorem markedLengthSpectrum_canonical_continuous_of_genus
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    Continuous (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus) := by
  change @Continuous (TeichmullerSpace.{0, 0} R) _
    (TeichmullerSpace.beltramiTopology R) _
    (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus)
  rw [TeichmullerSpace.beltramiTopology_eq_fromQC R hg hgenus
    (canonicalHandleGroupPresentation g)]
  let mT := TeichmullerSpace.qcMetricSpace R hg hgenus
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply continuous_pi
  intro c
  have hlog : Continuous (fun a : TeichmullerSpace.{0, 0} R =>
      Real.log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ)) :=
    (markedLengthSpectrum_log_lipschitz R hg hgenus c).continuous
  have hval : Continuous (fun a : TeichmullerSpace.{0, 0} R =>
      (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ)) := by
    apply (Real.continuous_exp.comp hlog).congr
    intro a
    exact Real.exp_log (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c).property
  exact hval.subtype_mk
    (fun a => (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c).property)

end LowDimensionalTopology.Geometry.Teichmuller
