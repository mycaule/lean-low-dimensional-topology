module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsPeripheralEnds
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelStabilizer
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundarySmallLoops

/-! Actual full periods of the three intrinsic cuffs have genuine interior
representatives in the three actual annular end patches, under any given
interior homeomorphism. The selected lift, concrete deck element, and literal
monodromy are retained. No cuff family or adjacency certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)

/-- The original exact-stabilizer kernel has three actual simple cuffs with
their genuine full periods represented inside the corresponding real end
patches, in outer/left/right order. These are loops for the same actual cover. -/
theorem pantsOriginalKernel_exists_peripheral_period_loops
    (hP : IsHyperbolicPairOfPants M P)
    (e : pantsNielsenKernel M P z ≃ₜ pantsPlanarRegion) :
    let N := pantsNielsenExtensionModel M P z
    let K := pantsNielsenKernel M P z
    let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
    ∃ q : Fin 3 → OriginalClosedGeodesic N,
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} ∧
      ∀ i, ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2),
        LiZhongQC.Covers N.halfPlaneCover A (q i).toLoop ∧
        range (q i).curve = N.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier ∧
        ∀ w : N.discCover ⁻¹' K,
          ∃ a : pantsNielsenLiftCarrier N K w,
          ∃ k : pantsNielsenStabilizer N K w,
            k.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∧
            ∃ β : Path (pantsOriginalLiftProjection N K w hK a)
              (pantsOriginalLiftProjection N K w hK a),
              (∀ t, e (β t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i) ∧
              pantsOriginalLiftFundamentalGroupEquiv N K w hK a
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = MulOpposite.op k := by
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let hK := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  obtain ⟨q, W, hq, hdistinct, hcensus, _hcluster, hW⟩ :=
    pantsOriginalKernel_cuffs_with_planar_end_neighborhoods M P z hP e
  refine ⟨q, hq, hdistinct, hcensus, ?_⟩
  intro i
  have hmem : range (q i).curve ∈
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} := by
    rw [← hcensus]
    exact mem_range_self i
  obtain ⟨x, hx, htrace⟩ := hmem
  obtain ⟨A, hA, ht, hcov, haxis, hloops⟩ :=
    hK.exists_arbitrarily_small_boundary_period_loops N K (q i) (hq i) hx htrace.symm
  refine ⟨A, hA, ht, hcov, haxis, ?_⟩
  intro w
  have hadj := pantsOriginalKernel_boundary_axis_adjacent M P z w (hHyperbolicAxis A hA ht)
    (by rw [← haxis, ← htrace]; exact connectedComponentIn_subset _ _)
  obtain ⟨a, k, hk, β, hβW, hmon⟩ := hloops w hadj (W i) (hW i).1 (hW i).2.1
  refine ⟨a, k, hk, β, ?_, hmon⟩
  intro t
  exact pantsModelEndNeighborhood_mem_patch i (e (β t)) ((hW i).2.2 (β t) (hβW t))

end LowDimensionalTopology.Geometry.Surfaces
