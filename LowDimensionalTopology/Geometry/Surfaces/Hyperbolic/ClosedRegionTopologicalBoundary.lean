/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutSurfaceTopology
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Gluing

/-! Identifying the topological boundary of literal region subtypes by
reusing LeanPool's invariance of domain in the plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Every point of a complex-charted space is an interior surface point
in LeanPool's intrinsic topological definition. -/
theorem complexChartedSpace_isInteriorPoint
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (x : Y) :
    GraphMinor.Surface.IsInteriorPoint x := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hC : GraphMinor.Surface.IsInteriorPoint (e x) := by
    obtain ⟨b⟩ := GraphMinor.Surface.exists_homeomorph_ball (e x) (show (0 : ℝ) < 1 by norm_num)
    exact ⟨Metric.ball (e x) 1, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), ⟨b⟩⟩
  have hT : GraphMinor.Surface.IsInteriorPoint (⟨e x, e.map_source hx⟩ : e.target) :=
    (GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding
      e.open_target.isOpenEmbedding_subtypeVal).mp hC
  have hS : GraphMinor.Surface.IsInteriorPoint (⟨x, hx⟩ : e.source) :=
    (GraphMinor.Surface.isInteriorPoint_homeomorph_iff e.toHomeomorphSourceTarget ⟨x, hx⟩).mp hT
  exact GraphMinor.Surface.isInteriorPoint_of_isOpenEmbedding e.open_source.isOpenEmbedding_subtypeVal hS

/-- Planar invariance of domain in an actual complex-charted target. -/
theorem complexChartedSpace_isOpen_image_of_injOn
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → Y} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  let e := chartAt ℂ (f a)
  let V := U ∩ f ⁻¹' e.source
  have haE : f a ∈ e.source := mem_chart_source ℂ (f a)
  have hV : IsOpen V := hf.isOpen_inter_preimage hU e.open_source
  have hg : ContinuousOn (fun z => e (f z)) V :=
    e.continuousOn.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)
  have hgi : InjOn (fun z => e (f z)) V := fun _ hz _ hw he =>
    hi hz.1 hw.1 (e.injOn hz.2 hw.2 he)
  have hG := GraphMinor.Surface.isOpen_image_of_injOn hV hg hgi
  have hGE : (fun z => e (f z)) '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have hO : IsOpen (e.symm '' ((fun z => e (f z)) '' V)) :=
    e.symm.isOpen_image_of_subset_source hG hGE
  have hfa : f a ∈ e.symm '' ((fun z => e (f z)) '' V) :=
    ⟨e (f a), ⟨a, ⟨ha, haE⟩, rfl⟩, e.left_inv haE⟩
  apply Filter.mem_of_superset (hO.mem_nhds hfa)
  rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz.1, (e.left_inv hz.2).symm⟩

/-- Intrinsic disc neighborhoods of a subset of a complex surface are
exactly its ambient interior points; no regularity of the subset is needed. -/
theorem complexChartedSpace_isInteriorPoint_subtype_iff
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (S : Set Y) (x : S) :
    GraphMinor.Surface.IsInteriorPoint x ↔ x.val ∈ interior S := by
  constructor
  · rintro ⟨U, hU, hxU, ⟨f⟩⟩
    let : Nonempty S := ⟨x⟩
    obtain ⟨b⟩ := GraphMinor.Surface.exists_homeomorph_ball (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨j, k, hj, _hk, _hjU, hkB, hleft, hright⟩ :=
      GraphMinor.Surface.exists_functions_of_homeomorph (b.trans f.symm)
    have hjc : ContinuousOn (fun z => (j z).val) (Metric.ball (0 : ℂ) 1) :=
      continuous_subtype_val.comp_continuousOn hj
    have hji : InjOn (fun z => (j z).val) (Metric.ball (0 : ℂ) 1) :=
      fun _ hz _ hw he => hleft.injOn hz hw (Subtype.ext he)
    have ho := complexChartedSpace_isOpen_image_of_injOn Metric.isOpen_ball hjc hji
    have hxj : x.val ∈ (fun z => (j z).val) '' Metric.ball (0 : ℂ) 1 :=
      ⟨k x, hkB hxU, congrArg Subtype.val (hright hxU)⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds hxj) (by
      rintro _ ⟨z, _hz, rfl⟩
      exact (j z).property))
  · intro hx
    have hpt : GraphMinor.Surface.IsInteriorPoint (⟨x.val, hx⟩ : interior S) :=
      (GraphMinor.Surface.isInteriorPoint_iff_of_isOpenEmbedding
        isOpen_interior.isOpenEmbedding_subtypeVal).mp (complexChartedSpace_isInteriorPoint x.val)
    have he : IsOpenEmbedding (Set.inclusion (interior_subset : interior S ⊆ S)) :=
      IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
    exact GraphMinor.Surface.isInteriorPoint_of_isOpenEmbedding he hpt

end LowDimensionalTopology.Geometry.Surfaces
