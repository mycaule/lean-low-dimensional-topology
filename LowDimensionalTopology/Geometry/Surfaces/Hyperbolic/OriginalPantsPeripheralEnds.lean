module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelCensus
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelCensus
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsEndNeighborhoods

/-! The actual intrinsic cuffs correspond to the three actual planar ends
under the same original interior homeomorphism. Whole cuff neighbourhoods map
into the previously identified annular patches, which is the needed geometric
bridge for original full-period loops and their original-cover monodromies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Auxiliary.Topology

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The original pants homeomorphism, on its literal same intrinsic kernel. -/
def pantsOriginalKernelPlanarHomeomorph (hP : IsHyperbolicPairOfPants M P) :
    pantsNielsenKernel M P z ≃ₜ pantsPlanarRegion :=
  (pantsNielsenKernelHomeomorph M P z hP).symm.trans hP.2.2.1.some

/-- Every given interior homeomorphism labels the three actual geometric
cuffs by the true outer/left/right ends and maps an entire neighbourhood of
each cuff, on the original interior, into that actual planar end patch. -/
theorem pantsOriginalKernel_cuffs_with_planar_end_neighborhoods
    (hP : IsHyperbolicPairOfPants M P)
    (e : pantsNielsenKernel M P z ≃ₜ pantsPlanarRegion) :
    ∃ (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
      (W : Fin 3 → Set (PantsNielsenExtension M P z)),
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
          connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T} ∧
      (∀ i a, a ∈ range (q i).curve → ∀ b,
        InteriorHomeomorphCluster e a b → b ∈ pantsModelBoundaryCircle i) ∧
      ∀ i, IsOpen (W i) ∧ range (q i).curve ⊆ W i ∧
        ∀ p : pantsNielsenKernel M P z, p.val ∈ W i →
          (e p).val ∈ pantsModelEndNeighborhood i := by
  classical
  let K := pantsNielsenKernel M P z
  let R' := pantsNielsenExtensionRiemannSurface M P z
  let := R'.t2Space
  let := R'.toRiemannAtlas.locallyCompactSpace
  have hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let I := {T : Set (PantsNielsenExtension M P z) //
    ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T}
  let : Fintype I := hK.frontier_components_finite.fintype
  have hKne : K.Nonempty := by
    let p : P := ⟨M.discCover z.val, z.property⟩
    exact ⟨(pantsNielsenKernelHomeomorph M P z hP p).val,
      (pantsNielsenKernelHomeomorph M P z hP p).property⟩
  let D := compactFrontierPartition K
    (hK.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨σ, hσ⟩ := frontier_partitions_equiv_with_cluster_correspondence
    hK.1 isOpen_pantsPlanarRegion hK.2.1 isCompact_closure_pantsPlanarRegion
    (pantsOriginalKernel_connectedInteriorNeighborhoods M P z hP)
    pantsPlanarRegion_frontier_small_preconnected e hKne D planarPantsFrontierPartition
  choose x hx htrace using fun i : Fin 3 => (σ.symm i).property
  choose q hq hqtrace using fun i => pantsOriginalKernel_geodesicFrontier M P z hP (x i) (hx i)
  have hqi (i : Fin 3) : range (q i).curve = (σ.symm i).val := (hqtrace i).trans (htrace i)
  have hcluster (i : Fin 3) (a : PantsNielsenExtension M P z) (ha : a ∈ range (q i).curve)
      (b : ℂ) (hc : InteriorHomeomorphCluster e a b) : b ∈ pantsModelBoundaryCircle i := by
    have ham : a ∈ D.piece (σ.symm i) := by
      change a ∈ (σ.symm i).val
      exact (hqi i).subset ha
    have hh := hσ (σ.symm i) a ham b hc
    change b ∈ pantsModelBoundaryCircle (σ (σ.symm i)) at hh
    rwa [σ.apply_symm_apply] at hh
  have hfront (i : Fin 3) : range (q i).curve ⊆ frontier K := by
    rw [hqtrace i]
    exact connectedComponentIn_subset _ _
  have hneigh (i : Fin 3) : ∃ W : Set (PantsNielsenExtension M P z),
      IsOpen W ∧ range (q i).curve ⊆ W ∧
        ∀ p : K, p.val ∈ W → (e p).val ∈ pantsModelEndNeighborhood i :=
    homeomorph_frontier_piece_neighborhood_image hK.1 isCompact_closure_pantsPlanarRegion
      (pantsOriginalKernel_connectedInteriorNeighborhoods M P z hP) e hKne
      (range (q i).curve) (hfront i) (pantsModelEndNeighborhood i)
      (pantsModelEndNeighborhood_isOpen i) (pantsModelEndNeighborhood_frontier_inside i)
      (fun a ha b hb => pantsModelBoundaryCircle_subset_endNeighborhood i (hcluster i a ha b hb))
  choose W hWo hqW heW using hneigh
  refine ⟨q, W, hq, ?_, ?_, hcluster, fun i => ⟨hWo i, hqW i, heW i⟩⟩
  · intro i j hij
    apply σ.symm.injective
    apply Subtype.ext
    rw [← hqi i, ← hqi j]
    exact hij
  · ext T
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x i, hx i, (hqtrace i).symm⟩
    · intro hT
      refine ⟨σ ⟨T, hT⟩, ?_⟩
      exact (hqi (σ ⟨T, hT⟩)).trans (congrArg Subtype.val (σ.symm_apply_apply ⟨T, hT⟩))

end LowDimensionalTopology.Geometry.Surfaces
