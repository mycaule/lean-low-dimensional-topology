module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CompleteHalfPlaneDevelopingGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Covering
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Basic

/-! The shared genuine flat developing-frame covering, built from actual
H-chart cocycles. Evaluation is analytic and locally isometric to the original
complete metric. No global developing map is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
variable {S : Type} [TopologicalSpace S] (D : CompleteHalfPlaneAtlas S)
def CompleteHalfPlaneAtlas.developingFrameChange
    (i j : D.index) (x : S) : NielsenDevelopingFrame :=
  by
    classical
    exact if hx : x ∈ D.chartOverlap i j then
      NielsenDevelopingFrame.ofIsometry (D.changeIsometry i j ⟨x, hx⟩)
    else 1

theorem CompleteHalfPlaneAtlas.developingFrameChange_self
    (i : D.index) (x : S)
    (hx : x ∈ (D.halfChart i).source) : D.developingFrameChange i i x = 1 := by
  rw [CompleteHalfPlaneAtlas.developingFrameChange,
    dite_eq_left (show x ∈ D.chartOverlap i i from ⟨hx, hx⟩)]
  change D.changeIsometry i i ⟨x, hx, hx⟩ = 1
  exact D.changeIsometry_self i x hx

theorem CompleteHalfPlaneAtlas.developingFrameChange_cocycle
    (i j k : D.index) (x : S)
    (hxi : x ∈ (D.halfChart i).source)
    (hxj : x ∈ (D.halfChart j).source)
    (hxk : x ∈ (D.halfChart k).source) :
    D.developingFrameChange j k x * D.developingFrameChange i j x =
      D.developingFrameChange i k x := by
  rw [CompleteHalfPlaneAtlas.developingFrameChange,
    dite_eq_left (show x ∈ D.chartOverlap j k from ⟨hxj, hxk⟩),
    CompleteHalfPlaneAtlas.developingFrameChange,
    dite_eq_left (show x ∈ D.chartOverlap i j from ⟨hxi, hxj⟩),
    CompleteHalfPlaneAtlas.developingFrameChange,
    dite_eq_left (show x ∈ D.chartOverlap i k from ⟨hxi, hxk⟩)]
  change D.changeIsometry j k ⟨x, hxj, hxk⟩ *
    D.changeIsometry i j ⟨x, hxi, hxj⟩ = D.changeIsometry i k ⟨x, hxi, hxk⟩
  exact D.changeIsometry_cocycle i j k x hxi hxj hxk

theorem CompleteHalfPlaneAtlas.developingFrameChange_apply
    (i j : D.index) (x : S)
    (hxi : x ∈ (D.halfChart i).source)
    (hxj : x ∈ (D.halfChart j).source) :
    developingFrameHomeomorph (D.developingFrameChange i j x) (D.halfChart i x) =
      D.halfChart j x := by
  rw [CompleteHalfPlaneAtlas.developingFrameChange,
    dite_eq_left (show x ∈ D.chartOverlap i j from ⟨hxi, hxj⟩)]
  exact D.changeIsometry_apply i j ⟨x, hxi, hxj⟩

theorem CompleteHalfPlaneAtlas.developingFrameChange_continuousOn
    (i j : D.index) :
    ContinuousOn (D.developingFrameChange i j) (D.chartOverlap i j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (D.changeIsometry_isLocallyConstant i j).comp NielsenDevelopingFrame.ofIsometry
  apply h.continuous.congr
  intro x
  change NielsenDevelopingFrame.ofIsometry (D.changeIsometry i j x) =
    D.developingFrameChange i j x.val
  rw [CompleteHalfPlaneAtlas.developingFrameChange, dite_eq_left x.property]

/-- The flat frame covering is constructed from the actual transition cocycle,
with a deliberately discrete fiber of genuine hyperbolic isometries. -/
def CompleteHalfPlaneAtlas.developingFrameBundleCore :
    FiberBundleCore D.index (S) NielsenDevelopingFrame where
  baseSet i := (D.halfChart i).source
  isOpen_baseSet i := (D.halfChart i).open_source
  indexAt x := (D.halfChart_cover x).choose
  mem_baseSet_at x := (D.halfChart_cover x).choose_spec
  coordChange i j x v := D.developingFrameChange i j x * v
  coordChange_self i x hx v := by rw [D.developingFrameChange_self i x hx, one_mul]
  continuousOn_coordChange i j := by
    have hC : ContinuousOn (D.developingFrameChange i j)
        ((D.halfChart i).source ∩ (D.halfChart j).source) :=
      D.developingFrameChange_continuousOn i j
    have hfst : ContinuousOn (fun p : (S) × NielsenDevelopingFrame =>
        D.developingFrameChange i j p.1)
        (((D.halfChart i).source ∩ (D.halfChart j).source) ×ˢ univ) :=
      hC.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hmul : Continuous (fun p : NielsenDevelopingFrame × NielsenDevelopingFrame => p.1 * p.2) :=
      continuous_of_discreteTopology
    exact hmul.comp_continuousOn (hfst.prodMk continuous_snd.continuousOn)
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, D.developingFrameChange_cocycle i j k x hx.1.1 hx.1.2 hx.2]

def CompleteHalfPlaneAtlas.DevelopingSpace : Type :=
  D.developingFrameBundleCore.TotalSpace

instance CompleteHalfPlaneAtlas.developingSpaceTopology : TopologicalSpace D.DevelopingSpace :=
  inferInstanceAs (TopologicalSpace D.developingFrameBundleCore.TotalSpace)

def CompleteHalfPlaneAtlas.developingProjection :
    D.DevelopingSpace → S := D.developingFrameBundleCore.proj

theorem CompleteHalfPlaneAtlas.developingProjection_isCoveringMap :
    IsCoveringMap D.developingProjection := by
  change IsCoveringMap (Bundle.TotalSpace.proj : D.developingFrameBundleCore.TotalSpace → _)
  exact FiberBundle.isCoveringMap

theorem CompleteHalfPlaneAtlas.developingProjection_surjective :
    Function.Surjective D.developingProjection := by
  intro x
  exact ⟨⟨x, (1 : NielsenDevelopingFrame)⟩, rfl⟩

/-- Evaluation of a flat frame at the actual coordinate of its base point. -/
def CompleteHalfPlaneAtlas.developingEvaluation (z : D.DevelopingSpace) : ℍ :=
  (developingFrameHomeomorph z.snd).symm
    (D.halfChart (D.developingFrameBundleCore.indexAt z.proj) z.proj)

/-- Evaluation is independent of the chosen local chart because the frame and coordinate
change by the same genuine isometry. -/
theorem CompleteHalfPlaneAtlas.developingEvaluation_localTriv
    (i : D.index) (z : D.DevelopingSpace)
    (hz : z.proj ∈ (D.halfChart i).source) :
    D.developingEvaluation z =
      (developingFrameHomeomorph ((D.developingFrameBundleCore.localTriv i z).2)).symm
        (D.halfChart i z.proj) := by
  let j := D.developingFrameBundleCore.indexAt z.proj
  have hj : z.proj ∈ (D.halfChart j).source :=
    D.developingFrameBundleCore.mem_baseSet_at z.proj
  apply (developingFrameHomeomorph ((D.developingFrameBundleCore.localTriv i z).2)).injective
  rw [Homeomorph.apply_symm_apply]
  change developingFrameHomeomorph
    (D.developingFrameChange j i z.proj * (show NielsenDevelopingFrame from z.snd))
    ((developingFrameHomeomorph z.snd).symm (D.halfChart j z.proj)) = _
  rw [map_mul]
  change developingFrameHomeomorph (D.developingFrameChange j i z.proj)
    (developingFrameHomeomorph z.snd
      ((developingFrameHomeomorph z.snd).symm (D.halfChart j z.proj))) = _
  rw [Homeomorph.apply_symm_apply]
  exact D.developingFrameChange_apply j i z.proj hj hz

theorem completeFrameEvaluation_continuous :
    Continuous (fun p : NielsenDevelopingFrame × ℍ => (developingFrameHomeomorph p.1).symm p.2) := by
  apply continuous_prod_of_discrete_left.mpr
  intro k
  exact (developingFrameHomeomorph k).symm.continuous

theorem CompleteHalfPlaneAtlas.developingEvaluation_continuous :
    Continuous D.developingEvaluation := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := D.developingFrameBundleCore.indexAt z.proj
  have hz : z.proj ∈ (D.halfChart i).source :=
    D.developingFrameBundleCore.mem_baseSet_at z.proj
  have htriv : ContinuousAt (D.developingFrameBundleCore.localTriv i) z :=
    (D.developingFrameBundleCore.localTriv i).toOpenPartialHomeomorph.continuousAt hz
  have hchart : ContinuousAt
      (fun w : D.DevelopingSpace => D.halfChart i w.proj) z :=
    ((D.halfChart i).continuousAt hz).comp
      D.developingProjection_isCoveringMap.continuous.continuousAt
  have hc := completeFrameEvaluation_continuous.continuousAt.comp (htriv.snd.prodMk hchart)
  apply hc.congr_of_eventuallyEq
  filter_upwards [D.developingProjection_isCoveringMap.continuous.continuousAt.preimage_mem_nhds
    ((D.halfChart i).open_source.mem_nhds hz)] with w hw
  exact D.developingEvaluation_localTriv i w hw

/-- In a genuine local frame the developing evaluation is one fixed global isometry
composed with the specified H chart and its actual covering projection. -/
theorem CompleteHalfPlaneAtlas.developingEvaluation_local_formula
    (z : D.DevelopingSpace) :
    ∃ (i : D.index) (k : NielsenDevelopingFrame),
      z.proj ∈ (D.halfChart i).source ∧
      ∀ᶠ w in 𝓝 z, D.developingEvaluation w =
        (developingFrameHomeomorph k).symm (D.halfChart i w.proj) := by
  let i := D.developingFrameBundleCore.indexAt z.proj
  let t := D.developingFrameBundleCore.localTriv i
  have hz : z.proj ∈ (D.halfChart i).source :=
    D.developingFrameBundleCore.mem_baseSet_at z.proj
  have ht : ContinuousAt t z := t.toOpenPartialHomeomorph.continuousAt hz
  have hs : {k : NielsenDevelopingFrame | k = (t z).2} ∈ 𝓝 (t z).2 :=
    (isOpen_discrete {k : NielsenDevelopingFrame | k = (t z).2}).mem_nhds rfl
  refine ⟨i, (t z).2, hz, ?_⟩
  filter_upwards [ht.snd.preimage_mem_nhds hs,
    D.developingProjection_isCoveringMap.continuous.continuousAt.preimage_mem_nhds
      ((D.halfChart i).open_source.mem_nhds hz)] with w hw hwsource
  rw [D.developingEvaluation_localTriv i w hwsource]
  exact congrArg (fun k : NielsenDevelopingFrame =>
    (developingFrameHomeomorph k).symm (D.halfChart i w.proj)) hw

theorem CompleteHalfPlaneAtlas.developingEvaluation_isLocalHomeomorph :
    IsLocalHomeomorph D.developingEvaluation := by
  apply IsLocalHomeomorph.mk
  intro z
  obtain ⟨i, k, hzi, hlocal⟩ := D.developingEvaluation_local_formula z
  obtain ⟨l, hzl, hl⟩ := D.developingProjection_isCoveringMap.isLocalHomeomorph z
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hlocal
  let e := (l.trans (D.halfChart i)).trans
    (developingFrameHomeomorph k).symm.toOpenPartialHomeomorph
  have hze : z ∈ e.source := by
    refine ⟨⟨hzl, ?_⟩, mem_univ _⟩
    change l z ∈ (D.halfChart i).source
    rwa [← hl]
  refine ⟨e.restr V, ⟨hze, hVo.interior_eq.symm ▸ hzV⟩, ?_⟩
  intro w hw
  change D.developingEvaluation w =
    (developingFrameHomeomorph k).symm (D.halfChart i (l w))
  rw [← hl]
  exact hV (interior_subset hw.2)

/-- The constructed evaluation is locally isometric relative to its actual covering
projection and the specified complete metric. -/
theorem CompleteHalfPlaneAtlas.developingEvaluation_locally_isometric
    (z : D.DevelopingSpace) :
    letI := (D.metric.replaceTopology D.topology_eq)
    ∃ W ∈ 𝓝 z, ∀ u ∈ W, ∀ v ∈ W,
      dist (D.developingEvaluation u) (D.developingEvaluation v) =
        dist (D.developingProjection u) (D.developingProjection v) := by
  let := (D.metric.replaceTopology D.topology_eq)
  obtain ⟨i, k, hzi, hlocal⟩ := D.developingEvaluation_local_formula z
  obtain ⟨r, hr, hdist⟩ := D.halfChart_locally_isometric i
    z.proj hzi
  let W := {w | D.developingEvaluation w =
      (developingFrameHomeomorph k).symm (D.halfChart i w.proj)} ∩
    D.developingProjection ⁻¹' Metric.ball z.proj r
  have hW : W ∈ 𝓝 z := inter_mem hlocal
    (D.developingProjection_isCoveringMap.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  refine ⟨W, hW, ?_⟩
  intro u hu v hv
  rw [hu.1, hv.1]
  calc
    dist ((developingFrameHomeomorph k).symm (D.halfChart i u.proj))
        ((developingFrameHomeomorph k).symm (D.halfChart i v.proj)) =
        dist (D.halfChart i u.proj) (D.halfChart i v.proj) :=
      by
        simpa only [Homeomorph.apply_symm_apply] using
          ((developingFrameHomeomorph_isometry k).dist_eq
            ((developingFrameHomeomorph k).symm (D.halfChart i u.proj))
            ((developingFrameHomeomorph k).symm (D.halfChart i v.proj))).symm
    _ = _ := hdist u.proj hu.2 v.proj hv.2

/-- The genuine atlas lifted along the constructed frame covering. -/
def CompleteHalfPlaneAtlas.developingAtlas : RiemannAtlas D.DevelopingSpace :=
  D.toRiemannAtlas.liftLocalHomeomorph D.developingProjection
    D.developingProjection_isCoveringMap.isLocalHomeomorph

theorem CompleteHalfPlaneAtlas.developingProjection_analytic :
    RiemannAnalyticMap D.developingAtlas D.toRiemannAtlas D.developingProjection :=
  D.toRiemannAtlas.liftLocalHomeomorph_projection_analytic D.developingProjection
    D.developingProjection_isCoveringMap.isLocalHomeomorph

theorem CompleteHalfPlaneAtlas.developingEvaluation_analytic :
    RiemannAnalyticMap D.developingAtlas (RiemannAtlas.ofManifold ℍ)
      D.developingEvaluation := by
  let := D.developingAtlas.toChartedSpace
  let := D.developingAtlas.isManifold
  let := D.toRiemannAtlas.toChartedSpace
  let := D.toRiemannAtlas.isManifold
  apply riemannAnalyticMap_of_contMDiff_ofManifold
  intro z
  obtain ⟨i, k, hzi, hlocal⟩ := D.developingEvaluation_local_formula z
  have hp := D.developingProjection_analytic.contMDiff.contMDiffAt (x := z)
  have hc := (D.halfChart_contMDiffAt i z.proj hzi).comp z hp
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (developingFrameHomeomorph k).symm := by
    have h := developingFrameHomeomorph_analytic k⁻¹
    have heq : developingFrameHomeomorph k⁻¹ = (developingFrameHomeomorph k).symm :=
      map_inv developingFrameHomeomorph k
    rw [heq] at h
    exact h.contMDiff_ofManifold
  exact (hk.contMDiffAt.comp z hc).congr_of_eventuallyEq hlocal

end LowDimensionalTopology.Geometry.Surfaces
