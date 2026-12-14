/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.NativeMirrorConvexSlice
import all LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.NativeMirrorConvexSlice
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicArcs

/-! A native segment between different original frontier components of an
open region with convex full lift has its entire open segment in the original
interior. The same true native lift and the same original frontier components
are used. Transport back to particular shortest C1 arcs is a separate step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- A native segment joining different actual projected frontier components
of a region with convex full lift has its whole open segment in the original
interior. The frontier components are compared in the same original surface. -/
theorem HyperbolicSurfaceModel.openHSegment_subset_preimage_of_distinct_frontier_components
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsOpen P)
    (hconv : HConvex (M.halfPlaneCover ⁻¹' P))
    (u v : ℍ) (hu : M.halfPlaneCover u ∈ frontier P) (hv : M.halfPlaneCover v ∈ frontier P)
    (hcomp : M.halfPlaneCover v ∉ connectedComponentIn (frontier P) (M.halfPlaneCover u)) :
    openHSegment u v ⊆ M.halfPlaneCover ⁻¹' P := by
  classical
  let S := M.halfPlaneCover ⁻¹' P
  have hSo : IsOpen S := hP.preimage M.halfPlaneCover_covering.continuous
  have hpreF : M.halfPlaneCover ⁻¹' frontier P = frontier S :=
    M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P
  have huF : u ∈ frontier S := hpreF ▸ hu
  have hvF : v ∈ frontier S := hpreF ▸ hv
  have huv : u ≠ v := by
    intro he
    subst v
    exact hcomp (mem_connectedComponentIn hu)
  have hseg : closedHSegment u v ⊆ closure S :=
    hconv.closure u (frontier_subset_closure huF) v (frontier_subset_closure hvF)
  obtain ⟨_a, _b, γ, s, t, _ha, _hb, _hab, hγiso, hline, hst, hs, ht, _hrest⟩ :=
    exists_ordered_geodesic_distance_crossRatio u v huv
  have hγ : IsHGeodesicParam γ := ⟨hγiso, hline⟩
  have hsegEq : closedHSegment u v = γ '' Icc s t := by
    rw [← hs, ← ht, closedHSegment_eq_image_Icc hγ hst]
  have huSeg : u ∈ closedHSegment u v := hsegEq.symm ▸ ⟨s, left_mem_Icc.mpr hst.le, hs⟩
  have hvSeg : v ∈ closedHSegment u v := hsegEq.symm ▸ ⟨t, right_mem_Icc.mpr hst.le, ht⟩
  have hconn : IsPreconnected (closedHSegment u v) := by
    rw [hsegEq]
    exact isPreconnected_Icc.image γ hγiso.continuous.continuousOn
  have hsome : (closedHSegment u v ∩ S).Nonempty := by
    by_contra hn
    have hsub : M.halfPlaneCover '' closedHSegment u v ⊆ frontier P := by
      rintro _ ⟨w, hw, rfl⟩
      have hwn : w ∉ S := fun hwS => hn ⟨w, hw, hwS⟩
      have hwF : w ∈ frontier S := by
        rw [hSo.frontier_eq]
        exact ⟨hseg hw, hwn⟩
      exact (Set.ext_iff.mp hpreF w).mpr hwF
    have himageconn := hconn.image M.halfPlaneCover M.halfPlaneCover_covering.continuous.continuousOn
    have hinto := himageconn.subset_connectedComponentIn (mem_image_of_mem M.halfPlaneCover huSeg) hsub
    exact hcomp (hinto (mem_image_of_mem M.halfPlaneCover hvSeg))
  let k : ℍ → ℂ := halfPlaneKleinCoordinate
  let U := k '' S
  let A : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (k u) (k v)
  have hk : Topology.IsOpenEmbedding k := isOpenEmbedding_halfPlaneKleinCoordinate
  have hUo : IsOpen U := hk.isOpenMap S hSo
  have hUc : Convex ℝ U := by
    have hh := (discHConvex_iff_klein_convex _).mp ((hConvex_iff_cayley_discHConvex S).mp hconv)
    rw [image_image] at hh
    exact hh
  have hfront (z : ℍ) (hz : z ∈ frontier S) : k z ∈ frontier U := by
    rw [hSo.frontier_eq] at hz
    rw [hUo.frontier_eq]
    refine ⟨image_closure_subset_closure_image hk.continuous ⟨z, hz.1, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    exact hz.2 (hk.injective he ▸ hw)
  obtain ⟨w, hwSeg, hwS⟩ := hsome
  have hkw : k w ∈ segment ℝ (k u) (k v) := by
    rw [← halfPlaneKlein_image_closedHSegment]
    exact mem_image_of_mem k hwSeg
  obtain ⟨a, _ha, haw⟩ : k w ∈ A '' Icc 0 1 := by
    simpa only [A, segment_eq_image_lineMap] using hkw
  have hAne : (A ⁻¹' U).Nonempty := by
    refine ⟨a, ?_⟩
    change A a ∈ U
    rw [haw]
    exact mem_image_of_mem k hwS
  have hA : A ⁻¹' U = Ioo 0 1 :=
    complex_open_convex_lineMap_preimage U hUc hUo (k u) (k v) (hfront u huF) (hfront v hvF) hAne
  intro z hz
  have hkz : k z ∈ openSegment ℝ (k u) (k v) := (klein_mem_openHSegment_iff huv).mpr hz
  obtain ⟨a, ha, hza⟩ : k z ∈ A '' Ioo 0 1 := by
    simpa only [A, openSegment_eq_image_lineMap] using hkz
  have haU : A a ∈ U := by change a ∈ A ⁻¹' U; rwa [hA]
  obtain ⟨w, hwS, hwa⟩ := haU
  exact hk.injective (hwa.trans hza) ▸ hwS

end LowDimensionalTopology.Geometry.Surfaces
