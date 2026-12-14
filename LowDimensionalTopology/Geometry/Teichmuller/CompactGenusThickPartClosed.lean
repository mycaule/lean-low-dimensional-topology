module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSystoleQCDistortion
public import LowDimensionalTopology.Geometry.Teichmuller.CompactGenusModuliTopology
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexQuotientTopology

/-!
# Closedness of the existing original thick part in its QC quotient topology

The complement pulls back to an open set in the original full-log QC
metric. Near one actual marked target with systole below the threshold,
the existing fixed-marking comparison theorem supplies an actual QC map
with small log dilatation. The original systole upper bound keeps the
nearby target below the same threshold.

Closedness then follows directly from the existing coinduced topology.
No surjectivity or positive smooth markability premise is needed for this
closed-set test. This proves closedness and makes no compactness claim.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

/-- The original full-systole thick subset is closed in the already defined
QC topology on the full compact-genus moduli set. -/
theorem compactGenusThickPart_isClosed
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (ε : ℝ) :
    letI : TopologicalSpace (CompactGenusModuliSpace g) :=
      CompactGenusModuliSpace.qcTopology R hg hgenus
    IsClosed (compactGenusThickPart (Nat.succ_le_of_lt hg) ε) := by
  unfold CompactGenusModuliSpace.qcTopology
  let mT := TeichmullerSpace.fromQCMetricSpace R hg hgenus
    (canonicalHandleGroupPresentation g)
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  change @IsClosed (CompactGenusModuliSpace g)
    (TopologicalSpace.coinduced (TeichmullerSpace.toCompactGenusModuli R hgenus)
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (compactGenusThickPart (Nat.succ_le_of_lt hg) ε)
  apply isClosed_coinduced.2
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.2
  intro a ha
  obtain ⟨m, rfl⟩ := Quotient.exists_rep a
  let S := m.toCompactGenusSurface hgenus
  let M := (S.surface.hyperbolicOfGenusGeTwo (Nat.succ_le_of_lt hg) S.hasGenus).model
  let s := originalHyperbolicSystole S.surface M
  have hs : s < ε := by
    apply lt_of_not_ge
    intro h
    apply ha
    change CompactGenusModuliSpace.mk S ∈ compactGenusThickPart (Nat.succ_le_of_lt hg) ε
    exact (compactGenusThickPart_mk_iff (Nat.succ_le_of_lt hg) ε S).2 h
  have hsnonneg : 0 ≤ s := by
    apply Real.sInf_nonneg
    rintro _ ⟨q, rfl⟩
    exact q.length_toReal_pos.le
  have hcont : Continuous (fun t : ℝ => Real.exp t * s) :=
    Real.continuous_exp.mul continuous_const
  have hzero : Real.exp (0 : ℝ) * s < ε := by simpa using hs
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Real.exp t * s < ε :=
    (hcont.tendsto 0).eventually (gt_mem_nhds hzero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hhalf : 0 < r / 2 := half_pos hr
  have hsmall : Real.exp (r / 2) * s < ε := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf]
    exact half_lt_self hr
  refine ⟨r / 2, hhalf, ?_⟩
  intro b hb
  obtain ⟨n, rfl⟩ := Quotient.exists_rep b
  have hdist : TeichmullerSpace.fromQCDistance R
      (TeichmullerSpace.mk m) (TeichmullerSpace.mk n) < r / 2 := by
    change dist (TeichmullerSpace.mk n) (TeichmullerSpace.mk m) < r / 2 at hb
    rw [dist_comm] at hb
    exact hb
  obtain ⟨f, K, hK, hf, hlog, _hmark⟩ :=
    m.exists_quasiconformal_map_of_distance_lt n hdist
  let T := n.toCompactGenusSurface hgenus
  let N := (T.surface.hyperbolicOfGenusGeTwo (Nat.succ_le_of_lt hg) T.hasGenus).model
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKexp : K ≤ Real.exp (r / 2) :=
    ((Real.log_lt_iff_lt_exp hKpos).1 hlog).le
  have hsys : originalHyperbolicSystole T.surface N ≤ K * s :=
    (originalHyperbolicSystole_qc_bounds S.surface T.surface M N f hf).2
  have htarget : originalHyperbolicSystole T.surface N < ε :=
    (hsys.trans (mul_le_mul_of_nonneg_right hKexp hsnonneg)).trans_lt hsmall
  change ¬ CompactGenusModuliSpace.mk T ∈ compactGenusThickPart (Nat.succ_le_of_lt hg) ε
  intro hT
  exact (not_le_of_gt htarget)
    ((compactGenusThickPart_mk_iff (Nat.succ_le_of_lt hg) ε T).1 hT)

end LowDimensionalTopology.Geometry.Teichmuller
