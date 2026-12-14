/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteCutAmbient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsLocalGeometry

/-! Approaching any point through a connected part of the original interior. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open LowDimensionalTopology.Unproved.Teichmuller

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} {C : Set (EssentialSimpleCircle S)}
  {R : RiemannSurface Y} {M : HyperbolicSurfaceModel R} {L : Set (Set Y)} {i : C(S, Y)}

/-- Around a point of the retained boundary there is just one local side in
the surface. In a sufficiently small chart its open part is convex. -/
theorem OriginalCompleteGeodesicBoundaryMetric.exists_connected_approach
    (G : OriginalCompleteGeodesicBoundaryMetric U A) {O : Set S} (hO : IsOpen O)
    {x : S} (hx : x ∈ O) :
    ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsPreconnected (V ∩ (U : Set S)) := by
  obtain ⟨e, he, hxe⟩ := G.cover x
  let j : originalBorderedHalfPlane → ℂ := fun u => u.val
  have hj : IsEmbedding j := UpperHalfPlane.isEmbedding_coe.comp IsEmbedding.subtypeVal
  have hn : e '' (e.source ∩ O) ∈ 𝓝 (e x) :=
    (e.isOpen_image_of_subset_source (e.open_source.inter hO) inter_subset_left).mem_nhds
      ⟨x, ⟨hxe, hx⟩, rfl⟩
  rw [hj.isInducing.nhds_eq_comap] at hn
  obtain ⟨B, hB, hsub⟩ := Filter.mem_comap.mp hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hB
  let D := Metric.ball (j (e x)) r
  let F := j ⁻¹' D
  have hf : F ⊆ e '' (e.source ∩ O) := (preimage_mono hball).trans hsub
  have ht : F ⊆ e.target := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := hf ha
    exact e.map_source hy.1
  let V := e.symm '' F
  refine ⟨V, e.symm.isOpen_image_of_subset_source (Metric.isOpen_ball.preimage hj.continuous) ht,
    ⟨e x, Metric.mem_ball_self hr, e.left_inv hxe⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hf hu
    rw [e.left_inv hy.1]
    exact hy.2
  let W := F ∩ {u | 0 < (j u).re}
  have hw : j '' W = D ∩ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨hu.1, hu.2⟩, u.val.im_pos⟩
    · rintro ⟨⟨hz, hp⟩, hi⟩
      exact ⟨⟨⟨z, hi⟩, le_of_lt hp⟩, ⟨hz, hp⟩, rfl⟩
  have hc : IsPreconnected W := by
    rw [← hj.isInducing.isPreconnected_image, hw]
    exact (((convex_ball (j (e x)) r).inter (convex_halfSpace_re_gt 0)).inter
      (convex_halfSpace_im_gt 0)).isPreconnected
  have heq : V ∩ (U : Set S) = e.symm '' W := by
    ext y
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      have h := (G.interior_iff e he _ (e.map_target (ht hu))).mp hy
      rw [e.right_inv (ht hu)] at h
      exact ⟨u, ⟨hu, h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, (G.interior_iff e he _ (e.map_target (ht hu))).mpr ?_⟩
      rw [e.right_inv (ht hu)]
      exact hp
  rw [heq]
  exact hc.image _ (e.continuousOn_symm.mono (inter_subset_left.trans ht))

/-- Density restricts to each open subset. -/
theorem subset_closure_inter_of_dense_open {T O : Set S} (hd : Dense T) (ho : IsOpen O) :
    O ⊆ closure (O ∩ T) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨a, ⟨haV, haO⟩, haT⟩ := hd.inter_open_nonempty _ (hV.inter ho) ⟨x, hxV, hx⟩
  exact ⟨a, haV, haO, haT⟩

/-- A connected open subset stays connected on deleting the retained boundary.
The argument uses contact through whole connected interior neighbourhoods. -/
theorem OriginalCompleteGeodesicBoundaryMetric.connected_inter_interior
    (G : OriginalCompleteGeodesicBoundaryMetric U A) (hd : Dense (U : Set S))
    {P : Set S} (ho : IsOpen P) (hc : IsConnected P) :
    IsConnected (P ∩ (U : Set S)) := by
  obtain ⟨x, hx⟩ := hd.inter_open_nonempty _ ho hc.nonempty
  let K := connectedComponentIn (P ∩ (U : Set S)) x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hK : K ⊆ P ∩ (U : Set S) := connectedComponentIn_subset _ _
  have hstay (y : S) (hy : y ∈ closure K ∩ P) :
      ∃ V : Set S, IsOpen V ∧ y ∈ V ∧ V ∩ (U : Set S) ⊆ K := by
    obtain ⟨V, hV, hyV, hVP, hv⟩ := G.exists_connected_approach ho hy.2
    obtain ⟨z, hzV, hzK⟩ := mem_closure_iff.mp hy.1 V hV hyV
    refine ⟨V, hV, hyV, ?_⟩
    unfold K
    rw [connectedComponentIn_eq hzK]
    exact hv.subset_connectedComponentIn ⟨hzV, (hK hzK).2⟩ (inter_subset_inter hVP Subset.rfl)
  have hp : P ⊆ interior (closure K) := by
    have hsub : closure K ∩ P ⊆ interior (closure K) := by
      intro y hy
      obtain ⟨V, hV, hyV, hv⟩ := hstay y hy
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (hV.mem_nhds hyV) (fun z hz =>
        closure_mono hv (subset_closure_inter_of_dense_open hd hV hz))
    exact hc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨x, hx.1, hsub ⟨subset_closure hxK, hx.1⟩⟩
      ((inter_subset_inter (closure_minimal interior_subset isClosed_closure) Subset.rfl).trans hsub)
  have he : P ∩ (U : Set S) = K := by
    refine subset_antisymm (fun y hy => ?_) hK
    obtain ⟨V, _, hyV, hv⟩ := hstay y ⟨interior_subset (hp hy.1), hy.1⟩
    exact hv ⟨hyV, hy.2⟩
  rw [he]
  exact ⟨⟨x, hxK⟩, isPreconnected_connectedComponentIn⟩

end LowDimensionalTopology.Geometry.Surfaces
