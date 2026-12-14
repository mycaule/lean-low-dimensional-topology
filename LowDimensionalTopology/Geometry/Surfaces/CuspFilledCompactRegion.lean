/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreCollars
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold

/-! Finitely many compact boundary components have disjoint neighborhoods. Adding finite interior punctures preserves regular closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


/-- Separate all members of a finite disjoint compact family in one Hausdorff ambient space. -/
theorem exists_pairwise_disjoint_open_of_compact {X I : Type} [TopologicalSpace X]
    [T2Space X] [Finite I] (C : I → Set X) (hc : ∀ i, IsCompact (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, C i ⊆ W i) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  let T := fun i => ⋃ j : {j // j ≠ i}, C j.val
  have hsep (i : I) : SeparatedNhds (C i) (T i) := by
    apply SeparatedNhds.of_isCompact_isCompact (hc i) (isCompact_iUnion (fun j : {j // j ≠ i} => hc j.val))
    exact disjoint_iUnion_right.mpr fun j => hd j.property.symm
  choose U V ho hp hU hV hd' using hsep
  refine ⟨fun i => U i ∩ ⋂ j : {j // j ≠ i}, V j.val,
    fun i => (ho i).inter (isOpen_iInter_of_finite (fun j => hp j.val)), ?_, ?_⟩
  · intro i x hx
    exact ⟨hU i hx, mem_iInter.mpr fun j =>
      hV j.val (mem_iUnion.mpr ⟨⟨i, j.property.symm⟩, hx⟩)⟩
  · intro i j hij
    exact (hd' i).mono inter_subset_left
      (fun _ hx => mem_iInter.mp hx.2 ⟨i, hij⟩)

/-- The complement of finitely many points is dense in any analytic surface. -/
theorem RiemannSurface.dense_of_finite_complement {Y : Type} [TopologicalSpace Y]
    (R : RiemannSurface Y) {V : Set Y} (hf : Vᶜ.Finite) : Dense V := by
  intro y
  obtain ⟨e, he, hy⟩ := R.cover y
  have h := (dense_univ.sdiff_finite (hf.image e)) (e y)
  refine mem_closure_iff.mpr fun W hW hyW => ?_
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp h (e.target ∩ e.symm ⁻¹' W)
    (e.symm.isOpen_inter_preimage hW) ⟨e.map_source hy, by rw [mem_preimage, e.left_inv hy]; exact hyW⟩
  refine ⟨e.symm z, hz.2, ?_⟩
  exact Classical.byContradiction fun hn => hz'.2 ⟨e.symm z, hn, e.right_inv hz.1⟩

/-- Cusp points are interior points of the filled region. Hence only
the old frontier remains, with no new circles around punctures. -/
theorem compact_region_fill_interior_points
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface Y) (j : X → Y) (hj : IsOpenEmbedding j)
    (hf : (range j)ᶜ.Finite) (B : Set X) (hB : IsConnected B)
    (hreg : B ⊆ closure (interior B))
    (hk : IsCompact (j '' B ∪ (range j)ᶜ))
    (hnew : (range j)ᶜ ⊆ interior (j '' B ∪ (range j)ᶜ)) :
    let K := j '' B ∪ (range j)ᶜ
    IsConnected K ∧ K ⊆ closure (interior K) ∧ frontier K = j '' frontier B := by
  intro K
  let := R.t2Space
  have hinc : j '' B ⊆ K := subset_union_left
  have hpre : j ⁻¹' K = B := by
    simp [K, preimage_image_eq _ hj.injective]
  have hcl : closure (j '' B) = K := by
    refine subset_antisymm (closure_minimal hinc hk.isClosed) ?_
    rintro y (hy | hy)
    · exact subset_closure hy
    · apply mem_closure_iff.mpr
      intro V hV hyV
      obtain ⟨u, hu, a, rfl⟩ := mem_closure_iff.mp (R.dense_of_finite_complement hf y)
        (V ∩ interior K) (hV.inter isOpen_interior) ⟨hyV, hnew hy⟩
      exact ⟨j a, hu.1, a, hpre.subset (mem_preimage.mpr (interior_subset hu.2)), rfl⟩
  refine ⟨hcl ▸ (hB.image j hj.continuous.continuousOn).closure, ?_, ?_⟩
  · rintro _ (hy | hy)
    · have hsub : j '' interior B ⊆ interior K :=
        interior_maximal ((image_mono interior_subset).trans hinc)
          (hj.isOpenMap _ isOpen_interior)
      exact closure_mono hsub (image_closure_subset_closure_image hj.continuous
        (image_mono hreg hy))
    · exact subset_closure (hnew hy)
  · have hp : j ⁻¹' frontier K = frontier B := by
      rw [hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous, hpre]
    rw [← hp, image_preimage_eq_of_subset]
    exact fun y hy => by_contra fun hn => hy.2 (hnew hn)


end LowDimensionalTopology.Geometry.Surfaces
