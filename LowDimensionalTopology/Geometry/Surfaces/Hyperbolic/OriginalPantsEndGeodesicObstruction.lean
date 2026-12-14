/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCirclePeriodLoops
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsPrimitivePeripheralPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffProjectionLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness

/-! A simple original geodesic whose full free class has an actual pants
end-patch representative is an actual boundary geodesic. The exact original
cover monodromy, primitive full periods and actual intrinsic cuff loops
identify that boundary without a maximality hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller

private theorem conjugate_same_word_or_inverse
    {G : Type*} [Group G] (k f w a b : G)
    (hk : a * k * a⁻¹ = w ∨ a * k * a⁻¹ = w⁻¹)
    (hf : b * f * b⁻¹ = w ∨ b * f * b⁻¹ = w⁻¹) :
    (a⁻¹ * b) * f * (a⁻¹ * b)⁻¹ = k ∨
      (a⁻¹ * b) * f * (a⁻¹ * b)⁻¹ = k⁻¹ := by
  have he : (a⁻¹ * b) * f * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * f * b⁻¹) * a := by group
  rw [he]
  rcases hk with hk | hk <;> rcases hf with hf | hf
  · left
    rw [hf, ← hk]
    group
  · right
    rw [hf, ← hk]
    group
  · right
    have hw : w = (a * k * a⁻¹)⁻¹ := by rw [hk, inv_inv]
    rw [hf, hw]
    group
  · left
    rw [hf, ← hk]
    group

set_option backward.isDefEq.respectTransparency false in
/-- An actual simple original geodesic in the full free class of a circle
in one actual annular end patch cannot lie inside the original pants.
The original surface need not be compact. -/
theorem IsHyperbolicPairOfPants.not_simple_geodesic_interior_of_end_representative
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (e : P ≃ₜ pantsPlanarRegion) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hsub : range q.curve ⊆ P) (β : C(Circle, P)) (i : Fin 3)
    (hβ : ∀ t, e (β t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i)
    (hfree : LiZhongQC.FreelyHomotopic
      (circleRepresentativeLoop ((ContinuousMap.subtypeVal P).comp β)) q.toLoop) : False := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨z₀, hz₀⟩ := M.discCover_surjective (β 1).val
  let z : M.discCover ⁻¹' P := ⟨z₀, by
    change M.discCover z₀ ∈ P
    rw [hz₀]
    exact (β 1).property⟩
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let J := pantsNielsenKernelHomeomorph M P z hP
  let eK : K ≃ₜ pantsPlanarRegion := J.symm.trans e
  let βK : C(Circle, K) := ⟨fun t => J (β t), J.continuous.comp β.continuous⟩
  have hK : IsHyperbolicPairOfPants N K := pantsOriginalKernel_isHyperbolicPairOfPants M P z hP
  let w : N.discCover ⁻¹' K := ⟨z.val, by
    rw [pantsNielsenExtensionModel_preimage_kernel M P z]
    exact mem_connectedComponentIn z.property⟩
  obtain ⟨a, k, B, hB, hdeckN, hcovN, δ, hδ, hmon⟩ :=
    originalPants_circle_exists_actual_period_and_monodromy N K w hK βK
  have hNM : N.group ≤ M.group := fun _ hg => hg.1
  have hBmem : discCayleyMobius B ∈ M.group := hB ▸ hNM k.property.1
  have hdeckM := (M.cayley_conjugate_mem_group_iff_deck B).mp hBmem
  have hcovM : LiZhongQC.Covers M.halfPlaneCover B
      (circleRepresentativeLoop ((ContinuousMap.subtypeVal P).comp β)) := by
    obtain ⟨γ, hγ, hproj, hend⟩ := hcovN
    refine ⟨γ, hγ, ?_, hend⟩
    intro t ht
    rw [← pantsNielsenExtensionProjection_halfPlaneCover M P z (γ t), hproj t ht,
      Path.extend_apply _ ht, Path.extend_apply _ ht]
    exact pantsNielsenExtensionProjection_kernelHomeomorph M P z hP (β (Circle.expLoop ⟨t, ht⟩))
  obtain ⟨hprimM, hhyper⟩ := original_loop_period_primitive_of_freelyHomotopic_simple_geodesic
    M q hq _ hfree B hdeckM hcovM
  have hprimN : IsPrimitive N.group k.val :=
    hB ▸ hprimM.restrict_subgroup hNM (hB ▸ k.property.1)
  have hhyperk : MobiusHyperbolic k.val := hB ▸ hhyper
  let : MulAction (pantsNielsenStabilizer N K w) (pantsNielsenLiftCarrier N K w) :=
    mobiusDomainAction (pantsOriginalLiftDomain N K w hK)
  obtain ⟨u, hu⟩ := (pantsOriginalLiftProjection_isQuotientCoveringMap N K w hK).surjective
    (eK.symm pantsPlanarBasepoint)
  have hbase : eK (pantsOriginalLiftProjection N K w hK u) = pantsPlanarBasepoint := by
    rw [hu, eK.apply_symm_apply]
  have hδend (t : I) : eK (δ t) ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i := by
    rw [hδ]
    change e (J.symm (J (β (Circle.expLoop t)))) ∈ _
    rw [J.symm_apply_apply]
    exact hβ _
  obtain ⟨g, hg⟩ := originalPants_end_primitive_period_conjugate_word_or_inverse
    N K w hK eK u hbase i a δ hδend k hmon hprimN hhyperk
  obtain ⟨cuff, hsimple, _hdistinct, hcensus, hperiods⟩ :=
    pantsOriginalKernel_exists_peripheral_period_loops M P z hP eK
  obtain ⟨A, hA, htA, hcovA, _haxis, hloops⟩ := hperiods i
  obtain ⟨a₀, k₀, hk₀, δ₀, hδ₀, hmon₀⟩ := hloops w
  have hAdeck := (N.cayley_conjugate_mem_group_iff_deck A).mp (hk₀ ▸ k₀.property.1)
  have hprim₀ : IsPrimitive N.group k₀.val := hk₀.symm ▸
    (cuff i).discPeriod_isPrimitive_of_covers N (hsimple i) A hAdeck hA htA hcovA
  have hhyper₀ : MobiusHyperbolic k₀.val := by
    rw [hk₀]
    exact mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  obtain ⟨g₀, hg₀⟩ := originalPants_end_primitive_period_conjugate_word_or_inverse
    N K w hK eK u hbase i a₀ δ₀ hδ₀ k₀ hmon₀ hprim₀ hhyper₀
  have hconj := conjugate_same_word_or_inverse k k₀ _ g g₀ hg hg₀
  have hfront : range (cuff i).curve ⊆ frontier K := by
    have hm : range (cuff i).curve ∈
        {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} := hcensus ▸ mem_range_self i
    obtain ⟨x, _hx, htrace⟩ := hm
    rw [← htrace]
    exact connectedComponentIn_subset _ _
  obtain ⟨r, hpoint, _hlen, _htrace, hrfront⟩ :=
    (cuff i).exists_original_pants_boundary_projection M P z hP hfront
  have hcovAr := (cuff i).covers_of_original_pants_projection M P z r hpoint A hcovA
  let fM : M.group := ⟨k₀.val, hNM k₀.property.1⟩
  let kM : M.group := ⟨k.val, hNM k.property.1⟩
  let gM : M.group := ⟨(g⁻¹ * g₀).val, hNM (g⁻¹ * g₀).property.1⟩
  have hconjM : gM * fM * gM⁻¹ = kM ∨ gM * fM * gM⁻¹ = kM⁻¹ := by
    rcases hconj with h | h
    · exact Or.inl (Subtype.ext (congrArg (fun v : pantsNielsenStabilizer N K w => v.val) h))
    · exact Or.inr (Subtype.ext (congrArg (fun v : pantsNielsenStabilizer N K w => v.val) h))
  obtain ⟨hhyperB, hcovBr⟩ := original_period_covers_conjugate_word_or_reverse
    M r A B hA htA hcovAr fM kM gM hk₀ hB hconjM
  have hBne := hhyperB.1.1
  have htB := (realSLMobius_hyperbolic_iff B hBne).mp hhyperB
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hqtrace := projected_arc_trace_eq_source_axis M hp B ((hΓ B).mpr hdeckM)
    hBne htB _ hcovM q hfree
  have hrtrace := original_axis_image_of_oriented_or_reversed_cover M r B hdeckM hBne htB hcovBr
  have hqfront : range q.curve ⊆ frontier P := hqtrace.trans hrtrace.symm ▸ hrfront
  exact (hP.1.frontier_eq ▸ hqfront (mem_range_self 0)).2 (hsub (mem_range_self 0))

end LowDimensionalTopology.Geometry.Surfaces
