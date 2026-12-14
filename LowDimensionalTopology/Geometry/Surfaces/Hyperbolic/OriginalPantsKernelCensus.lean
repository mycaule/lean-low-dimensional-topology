module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelBoundary
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsBoundaryComponents
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsBoundaryLocal
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.FrontierComponentHomeomorph

/-! The actual intrinsic frontier of the original exact-stabilizer kernel has
exactly three components. The interior homeomorphism is used through its real
cluster relation; no homeomorphism of ambient closures is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Auxiliary.Topology

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

/-- Convexity of the actual full lift gives arbitrarily small connected
approach neighbourhoods in the unchanged quotient region. -/
theorem HyperbolicSurfaceModel.connectedInteriorNeighborhoods_of_convex_preimage
    (M : HyperbolicSurfaceModel R) (P : Set X) (hc : HConvex (M.halfPlaneCover ⁻¹' P)) :
    ConnectedInteriorNeighborhoods P := by
  intro x _hx O hO
  obtain ⟨u, rfl⟩ := M.halfPlaneCover_surjective x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (M.halfPlaneCover_covering.continuous.continuousAt.preimage_mem_nhds hO)
  let W := M.halfPlaneCover '' Metric.ball u r
  have hW : IsOpen W := M.halfPlaneCover_covering.isOpenMap _ Metric.isOpen_ball
  have hxW : M.halfPlaneCover u ∈ W := ⟨u, Metric.mem_ball_self hr, rfl⟩
  refine ⟨W, hW.mem_nhds hxW, ?_, ?_⟩
  · rintro y ⟨v, hv, rfl⟩
    exact hball hv
  · have him : W ∩ P = M.halfPlaneCover '' (Metric.ball u r ∩ M.halfPlaneCover ⁻¹' P) := by
      rw [image_inter_preimage]
    rw [him]
    have hc' : HConvex (Metric.ball u r ∩ M.halfPlaneCover ⁻¹' P) := by
      intro a ha b hb c hc'
      exact ⟨hConvex_metric_ball u r a ha.1 b hb.1 hc', hc a ha.2 b hb.2 hc'⟩
    exact hc'.isPreconnected.image M.halfPlaneCover M.halfPlaneCover_covering.continuous.continuousOn

variable (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The whole intrinsic-kernel preimage is the actual convex chosen lift,
not a disconnected union of further ambient translates. -/
theorem pantsOriginalKernel_halfPlane_preimage_hConvex (hP : IsHyperbolicPairOfPants M P) :
    HConvex ((pantsNielsenExtensionModel M P z).halfPlaneCover ⁻¹' pantsNielsenKernel M P z) := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  have hpre : (pantsNielsenExtensionModel M P z).halfPlaneCover ⁻¹' pantsNielsenKernel M P z = E ⁻¹' C := by
    change E ⁻¹' ((pantsNielsenExtensionModel M P z).discCover ⁻¹' pantsNielsenKernel M P z) = _
    rw [pantsNielsenExtensionModel_preimage_kernel M P z]
  rw [hpre]
  apply (hConvex_iff_cayley_discHConvex _).mpr
  have hmap : (fun u : ℍ => discFiniteHomeomorph (E u)) = halfPlaneToDisc := by
    funext u
    exact discFiniteHomeomorph.apply_symm_apply (halfPlaneToDisc u)
  have him : halfPlaneToDisc '' (E ⁻¹' C) = discFiniteHomeomorph '' C := by
    have hh := congrArg (Set.image discFiniteHomeomorph) (E.image_preimage C)
    erw [image_image] at hh
    rw [hmap] at hh
    exact hh
  rw [him]
  exact hP.disc_component_convex M P z

/-- Every actual intrinsic cuff point has cofinal connected interior
neighbourhoods. This is proved before and independently of the cuff census. -/
theorem pantsOriginalKernel_connectedInteriorNeighborhoods (hP : IsHyperbolicPairOfPants M P) :
    ConnectedInteriorNeighborhoods (pantsNielsenKernel M P z) :=
  (pantsNielsenExtensionModel M P z).connectedInteriorNeighborhoods_of_convex_preimage _
    (pantsOriginalKernel_halfPlane_preimage_hConvex M P z hP)

private def compactFrontierPartition {Y : Type*} [TopologicalSpace Y]
    (U : Set Y) (hcompact : IsCompact (frontier U)) :
    CompactFrontierPartition U
      {T : Set Y // ∃ x ∈ frontier U, connectedComponentIn (frontier U) x = T} where
  piece := Subtype.val
  compact := by
    rintro ⟨T, x, hx, rfl⟩
    let : CompactSpace (frontier U) := isCompact_iff_compactSpace.mp hcompact
    change IsCompact (connectedComponentIn (frontier U) x)
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  connected := by
    rintro ⟨T, x, hx, rfl⟩
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  disjoint := by
    intro i j hij
    apply disjoint_left.mpr
    intro w hwi hwj
    obtain ⟨x, _hx, hx⟩ := i.property
    obtain ⟨y, _hy, hy⟩ := j.property
    apply hij
    apply Subtype.ext
    rw [← hx, ← hy]
    exact (connectedComponentIn_eq (hx.symm ▸ hwi)).trans
      (connectedComponentIn_eq (hy.symm ▸ hwj)).symm
  cover := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨x, _hx, hx⟩ := i.property
      exact connectedComponentIn_subset (frontier U) x (hx.symm ▸ hi)
    · intro hy
      exact mem_iUnion.mpr ⟨⟨connectedComponentIn (frontier U) y, y, hy, rfl⟩,
        mem_connectedComponentIn hy⟩

private def planarPantsFrontierPartition : CompactFrontierPartition pantsPlanarRegion (Fin 3) where
  piece := pantsModelBoundaryCircle
  compact := isCompact_pantsModelBoundaryCircle
  connected := isConnected_pantsModelBoundaryCircle
  disjoint := pantsModelBoundaryCircle_pairwise_disjoint
  cover := frontier_pantsPlanarRegion.symm

/-- The actual intrinsic frontier components of the SAME original kernel are
in bijection with the three actual circles of the planar pants. The proof uses
the original interior homeomorphism and actual cofinal connected approaches. -/
theorem pantsOriginalKernel_frontierComponents_equiv_fin
    (hP : IsHyperbolicPairOfPants M P) :
    Nonempty
      ({T : Set (PantsNielsenExtension M P z) //
        ∃ x ∈ frontier (pantsNielsenKernel M P z),
          connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T} ≃ Fin 3) := by
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let R' := pantsNielsenExtensionRiemannSurface M P z
  let := R'.t2Space
  let := R'.toRiemannAtlas.locallyCompactSpace
  have hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let I := {T : Set (PantsNielsenExtension M P z) //
    ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T}
  let : Fintype I := hK.frontier_components_finite.fintype
  let e : K ≃ₜ pantsPlanarRegion := (pantsNielsenKernelHomeomorph M P z hP).symm.trans hP.2.2.1.some
  have hKne : K.Nonempty := by
    let p : P := ⟨M.discCover z.val, z.property⟩
    exact ⟨(pantsNielsenKernelHomeomorph M P z hP p).val,
      (pantsNielsenKernelHomeomorph M P z hP p).property⟩
  exact frontier_partitions_equiv_of_homeomorph hK.1 isOpen_pantsPlanarRegion
    hK.2.1 isCompact_closure_pantsPlanarRegion
    (pantsOriginalKernel_connectedInteriorNeighborhoods M P z hP)
    pantsPlanarRegion_frontier_small_preconnected e hKne
    (compactFrontierPartition K (hK.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure))
    planarPantsFrontierPartition

/-- Exactly three intrinsic components, without asserting distinct ambient
images under the natural projection to the original surface. -/
theorem pantsOriginalKernel_frontierComponents_ncard (hP : IsHyperbolicPairOfPants M P) :
    {T : Set (PantsNielsenExtension M P z) |
      ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T}.ncard = 3 := by
  obtain ⟨e⟩ := pantsOriginalKernel_frontierComponents_equiv_fin M P z hP
  exact (Nat.card_congr e).trans (Nat.card_fin 3)

/-- Three actual simple full-period original geodesics enumerate all and only
the intrinsic cuffs of the unchanged chosen-lift kernel. No cuff family is
supplied as a premise, and no ambient image is required to distinguish copies. -/
theorem pantsOriginalKernel_exists_three_cuffs (hP : IsHyperbolicPairOfPants M P) :
    ∃ q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z),
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
          connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T} := by
  classical
  obtain ⟨e⟩ := pantsOriginalKernel_frontierComponents_equiv_fin M P z hP
  choose x hx htrace using fun i : Fin 3 => (e.symm i).property
  choose q hq hqtrace using fun i => pantsOriginalKernel_geodesicFrontier M P z hP (x i) (hx i)
  have hqi (i : Fin 3) : range (q i).curve = (e.symm i).val := (hqtrace i).trans (htrace i)
  refine ⟨q, hq, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    apply Subtype.ext
    rw [← hqi i, ← hqi j]
    exact hij
  · ext T
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x i, hx i, (hqtrace i).symm⟩
    · intro hT
      refine ⟨e ⟨T, hT⟩, ?_⟩
      exact (hqi (e ⟨T, hT⟩)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨T, hT⟩))

end LowDimensionalTopology.Geometry.Surfaces
