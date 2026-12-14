/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringAreaBound
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalIsometryArea

/-! Actual hyperbolic area does not increase under a locally isometric map of an open subsurface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

open MeasureTheory
open scoped Pointwise

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
  (V : Set X) (hV : IsOpen V) (f : V → Y) (hf : Continuous f)
  (hloc : ∀ x : V, ∃ W : Set V, W ∈ 𝓝 x ∧ ∀ a ∈ W, ∀ b ∈ W,
    N.distance (f a) (f b) = M.distance a.val b.val)

include hV hf hloc

set_option backward.isDefEq.respectTransparency false in
private theorem exists_local_area_control (x : V) :
    ∃ E : Set V, IsOpen E ∧ x ∈ E ∧ ∀ A : Set V, MeasurableSet A → A ⊆ E →
      N.areaMeasure (f '' A) ≤ M.areaMeasure (Subtype.val '' A) := by
  classical
  obtain ⟨W, hxW, hW⟩ := hloc x
  obtain ⟨y, hy⟩ := N.halfPlaneCover_surjective (f x)
  obtain ⟨t, hyt, ht⟩ := N.halfPlaneCover_covering.isLocalHomeomorph y
  obtain ⟨s, hs, hsd⟩ := N.exists_halfPlaneCover_isometryOn_ball y
  let D := t.target ∩ t.symm ⁻¹' Metric.ball y s
  have hD : IsOpen D := t.symm.isOpen_inter_preimage Metric.isOpen_ball
  have hfx : f x ∈ D := by
    rw [← hy, ht]
    exact ⟨t.map_source hyt, by simp only [mem_preimage, t.left_inv hyt, Metric.mem_ball_self hs]⟩
  obtain ⟨E, hE, hEo, hxE⟩ := mem_nhds_iff.mp
    (inter_mem hxW ((hD.preimage hf).mem_nhds (show x ∈ f ⁻¹' D from hfx)))
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x.val
  obtain ⟨r, hr, hrd⟩ := M.exists_halfPlaneCover_isometryOn_ball z
  let B := connectedComponentIn
    (Metric.ball z r ∩ M.halfPlaneCover ⁻¹' (Subtype.val '' E)) z
  have hBo : IsOpen B := (Metric.isOpen_ball.inter
    ((hV.isOpenEmbedding_subtypeVal.isOpenMap E hEo).preimage
      M.halfPlaneCover_covering.continuous)).connectedComponentIn
  have hzB : z ∈ B := mem_connectedComponentIn ⟨Metric.mem_ball_self hr, ⟨x, hxE, hz.symm⟩⟩
  have hB : B ⊆ Metric.ball z r ∩ M.halfPlaneCover ⁻¹' (Subtype.val '' E) :=
    connectedComponentIn_subset _ _
  let k := Function.extend (Subtype.val : V → X) f (fun _ => f x)
  have hk (a : V) : k a.val = f a := Subtype.val_injective.extend_apply f _ a
  let L := fun u => t.symm (k (M.halfPlaneCover u))
  have hL (u) (hu : u ∈ B) : L u ∈ Metric.ball y s ∧
      N.halfPlaneCover (L u) = k (M.halfPlaneCover u) := by
    obtain ⟨a, ha, hea⟩ := (hB hu).2
    have hfa : f a ∈ D := (hE ha).2
    dsimp only [L]
    rw [← hea, hk, ht, t.right_inv hfa.1]
    exact ⟨hfa.2, rfl⟩
  obtain ⟨g, hg⟩ := exists_realGL_eqOn_of_dist_eq_on_open hBo ⟨z, hzB⟩ L (by
    intro u hu v hv
    rw [← hsd _ (hL u hu).1 _ (hL v hv).1, (hL u hu).2, (hL v hv).2,
      ← hrd _ (hB hu).1 _ (hB hv).1]
    obtain ⟨a, ha, hea⟩ := (hB hu).2
    obtain ⟨b, hb, heb⟩ := (hB hv).2
    rw [← hea, ← heb, hk, hk]
    exact hW _ (hE ha).1 _ (hE hb).1)
  let E' : Set V := Subtype.val ⁻¹' (M.halfPlaneCover '' B)
  refine ⟨E', (M.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap B hBo).preimage
    continuous_subtype_val, ⟨z, hzB, hz⟩, ?_⟩
  intro A hA hAE
  let T := B ∩ M.halfPlaneCover ⁻¹' (Subtype.val '' A)
  have hT : MeasurableSet T := hBo.measurableSet.inter
    ((hV.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hA).preimage
      M.halfPlaneCover_covering.continuous.measurable)
  have hTA : M.halfPlaneCover '' T = Subtype.val '' A := by
    refine subset_antisymm (image_subset_iff.mpr inter_subset_right) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, he⟩ := hAE ha
    exact ⟨u, ⟨hu, a, ha, he.symm⟩, he⟩
  have hinc : f '' A ⊆ N.halfPlaneCover '' (g • T) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, he⟩ := hAE ha
    refine ⟨g • u, ⟨u, ⟨hu, a, ha, he.symm⟩, rfl⟩, ?_⟩
    exact (congrArg N.halfPlaneCover (hg u hu)).trans
      ((hL u hu).2.trans ((congrArg k he).trans (hk a)))
  have hBi : InjOn M.halfPlaneCover B := by
    let := M.metricSpace
    intro u hu v hv huv
    apply dist_eq_zero.mp
    rw [← hrd _ (hB hu).1 _ (hB hv).1, huv]
    exact dist_self _
  calc
    _ ≤ N.areaMeasure (N.halfPlaneCover '' (g • T)) := measure_mono hinc
    _ ≤ volume (g • T) := N.areaMeasure_halfPlaneCover_image_le _ (hT.const_smul g)
    _ = volume T := measure_smul volume g T
    _ = M.areaMeasure (M.halfPlaneCover '' T) :=
      (M.areaMeasure_halfPlaneCover_image_subset_of_injOn B hBo
        ⟨⟨z, hzB⟩, isPreconnected_connectedComponentIn⟩ hBi T hT inter_subset_left).symm
    _ = _ := congrArg M.areaMeasure hTA

set_option backward.isDefEq.respectTransparency false in
/-- The density area of the image of an open subsurface under any locally
isometric map is bounded by the original area, even for overlapping sheets. -/
theorem HyperbolicSurfaceModel.areaMeasure_range_le_of_locally_isometric :
    N.areaMeasure (range f) ≤ M.areaMeasure V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    rw [Set.range_eq_empty f, measure_empty]
    exact bot_le
  | inr h =>
    let := R.secondCountableTopology
    choose E hE hx harea using exists_local_area_control M N V hV f hf hloc
    have hcover : univ ⊆ ⋃ x, E x := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
    obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover E hE hcover
    let D := disjointed (fun n => E (c n))
    have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (fun n => (hE _).measurableSet)
    have hcov : ⋃ n, D n = univ := iUnion_disjointed.trans (eq_univ_of_univ_subset hc)
    have hdis : Pairwise (fun m n => Disjoint (Subtype.val '' D m) (Subtype.val '' D n)) :=
      fun _ _ hij => disjoint_image_of_injective Subtype.val_injective
        (disjoint_disjointed (fun n => E (c n)) hij)
    calc
      _ = N.areaMeasure (⋃ n, f '' D n) := by rw [← image_iUnion, hcov, image_univ]
      _ ≤ ∑' n, N.areaMeasure (f '' D n) := measure_iUnion_le _
      _ ≤ ∑' n, M.areaMeasure (Subtype.val '' D n) :=
        tsum_le_tsum fun n => harea _ _ (hD n) (disjointed_subset _ n)
      _ = M.areaMeasure (⋃ n, Subtype.val '' D n) :=
        (measure_iUnion hdis fun n =>
          hV.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr (hD n)).symm
      _ = _ := by rw [← image_iUnion, hcov, image_univ, Subtype.range_val]


end LowDimensionalTopology.Geometry.Surfaces
