module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.Realization.GeneralSignatureTargetCore

/-!
# Actual closed geodesics lie in the same group's closed Nielsen core

The full-period matrix of an original geodesic belongs, by actual Cayley
conjugation, to the original disc group. Its two axis endpoints are therefore
limit points of that same group. Convexity places the whole axis in the closed
Nielsen region. The original quotient projection retains this containment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open DiscreteGroups Fuchsian Hyperbolic Mobius

private theorem hyperbolicAxis_subset_halfPlaneNielsenClosure
    {H : Subgroup complexMobiusGroup} (D : FuchsianDisc H)
    (hD : D.carrier = openHalfPlaneSet) (hNE : IsNonElementary H)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hmem : realSLMobius A ∈ H)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2) :
    (hHyperbolicAxis A hA ht).carrier ⊆
      closure (halfPlaneBoundaryPoint ⁻¹' D.nielsenRegion hNE) := by
  let N := halfPlaneBoundaryPoint ⁻¹' D.nielsenRegion hNE
  have hprops := D.nielsenRegion_properties hNE
  have he : halfPlaneBoundaryPoint '' N = D.nielsenRegion hNE := by
    rw [image_preimage_eq_inter_range, halfPlaneBoundaryPoint_range]
    exact inter_eq_left.mpr (hprops.1.trans_eq hD)
  have hc : HConvex N := by
    apply (D.hyperbolicallyConvex_halfPlane hD N).mp
    change D.HyperbolicallyConvex (halfPlaneBoundaryPoint '' N)
    rw [he]
    exact hprops.2.2.2.1
  have hlim : mobiusLimitSet H ⊆ closure (halfPlaneBoundaryPoint '' N) := by
    rw [he]
    exact nielsen_limitSet_subset_closure H hNE _ hprops.2.1 hprops.2.2.2.2
  apply halfPlaneLine_subset_closure_of_ideal_closure N hc
  apply Subset.trans _ hlim
  rw [hHyperbolicAxis_idealEndpoints]
  intro p hp
  exact mobius_parabolic_or_loxodromic_fixed_mem_limitSet H hNE
    ⟨realSLMobius A, hmem⟩
    (Or.inr ((realSLMobius_hyperbolic_iff A hA).mpr ht).1) p hp

private def nielsenDiscCoordinate : ℍ ≃ₜ extendedUnitDisc :=
  cayleyHomeomorph.trans discFiniteHomeomorph.symm

private theorem nielsenDiscCoordinate_coe (z : ℍ) :
    (nielsenDiscCoordinate z).val = cayleyMobius.val (halfPlaneBoundaryPoint z) := by
  have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc z)
  change _ = cayleyMobius.val (((z : ℂ) : ExtendedComplex))
  rw [cayleyMobius_apply, extendedCayley_halfPlane]
  exact he

variable {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}
variable {M : HyperbolicSurfaceModel RY}

private theorem original_axis_discLift_mem_closedNielsenCore
    (hNE : IsNonElementary M.group)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    {z : ℍ} (hz : z ∈ (hHyperbolicAxis A hA ht).carrier) :
    nielsenDiscCoordinate z ∈
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) := by
  let P := originalHyperbolicDiscGroup M
  let D := P.asFuchsianDisc.nielsenConjugate cayleyMobius⁻¹
  have hD : D.carrier = openHalfPlaneSet := by
    change cayleyMobius.val.symm '' extendedUnitDisc = openHalfPlaneSet
    rw [← cayleyMobius_image_openHalfPlane, Equiv.symm_image_image]
  have hf := M.cayley_conjugate_mem_group_of_deck A hdeck
  have hmem : realSLMobius A ∈
      DiscreteGroups.Action.Actions.subgroupConjugate cayleyMobius⁻¹ M.group := by
    apply (DiscreteGroups.Action.Actions.mem_subgroupConjugate_iff _ _ _).mpr
    refine ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹, hf, ?_⟩
    group
  have haxis := hyperbolicAxis_subset_halfPlaneNielsenClosure D hD
    (hNE.conjugation cayleyMobius⁻¹) A hmem hA ht hz
  have hconj : cayleyMobius.val.symm '' P.asFuchsianDisc.nielsenRegion hNE =
      D.nielsenRegion (hNE.conjugation cayleyMobius⁻¹) :=
    nielsenRegion_conjugation_image P.asFuchsianDisc hNE cayleyMobius⁻¹
  apply map_mem_closure nielsenDiscCoordinate.continuous haxis
  intro w hw
  change (nielsenDiscCoordinate w).val ∈ P.asFuchsianDisc.nielsenRegion hNE
  rw [nielsenDiscCoordinate_coe]
  change halfPlaneBoundaryPoint w ∈ D.nielsenRegion (hNE.conjugation cayleyMobius⁻¹) at hw
  rw [← hconj] at hw
  obtain ⟨p, hp, he⟩ := hw
  rw [← he, Equiv.apply_symm_apply]
  exact hp

/-- The actual Cayley image of any point on an original hyperbolic deck axis
lies in the same group's closed Nielsen core. This exposes the existing axis
argument for original subsurface stabilizers without replacing their covering. -/
theorem HyperbolicSurfaceModel.axis_discLift_mem_closedNielsenCore
    (M : HyperbolicSurfaceModel RY) (hNE : IsNonElementary M.group)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    {z : ℍ} (hz : z ∈ (hHyperbolicAxis A hA ht).carrier) :
    discFiniteHomeomorph.symm (halfPlaneToDisc z) ∈
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) :=
  original_axis_discLift_mem_closedNielsenCore hNE A hdeck hA ht hz

/-- Every point of an actual original closed geodesic lies in the closed
Nielsen core of the unchanged whole group and original quotient model. -/
theorem OriginalClosedGeodesic.trace_subset_modelConvexCore
    (q : OriginalClosedGeodesic M) (hNE : IsNonElementary M.group) :
    range q.curve ⊆ originalModelConvexCore M hNE := by
  let := RY.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov]
  rintro y ⟨z, hz, rfl⟩
  change M.homeomorph (M.halfPlaneCover z) ∈
    mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) ''
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE)
  refine ⟨nielsenDiscCoordinate z, original_axis_discLift_mem_closedNielsenCore hNE A
    (fun w => LiZhongQC.s30a_p_smul hp hAΓ w) hA ht hz, ?_⟩
  exact (M.homeomorph.apply_symm_apply _).symm

/-- Pulling the actual projected closed core back along the original cover
recovers the closed core itself, using saturation of the original open core. -/
theorem HyperbolicSurfaceModel.preimage_modelConvexCore
    (M : HyperbolicSurfaceModel RY) (hNE : IsNonElementary M.group) :
    M.discCover ⁻¹' originalModelConvexCore M hNE =
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) hNE) := by
  let P := originalHyperbolicDiscGroup M
  have hπ := mobiusDomainProjection_isOpenQuotientMap P.domain
  have he := hπ.isOpenMap.preimage_closure_eq_closure_preimage hπ.continuous
    (threeBoundaryOpenCore P hNE)
  rw [closure_threeBoundaryOpenCore, preimage_threeBoundaryOpenCore] at he
  let Q := MobiusDomainQuotient (unitDiscMobiusInvariantDomain M.group M.invariant)
  let π : extendedUnitDisc → Q :=
    mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant)
  let C : Set Q := threeBoundaryClosedCore P hNE
  ext z
  have hmem : M.homeomorph (M.homeomorph.symm (π z)) ∈ C ↔ π z ∈ C :=
    (congrArg (fun w : Q => w ∈ C) (M.homeomorph.apply_symm_apply (π z))).to_iff
  exact hmem.trans (Set.ext_iff.mp he z)

open LowDimensionalTopology.Geometry.Teichmuller

/-- Every prescribed closed geodesic boundary curve lies in the same
original model's closed core. No core identity is assumed. -/
theorem OriginalGeodesicBoundaryRegion.boundary_subset_modelConvexCore
    (D : OriginalGeodesicBoundaryRegion M) :
    hubbardCurveUnion D.boundary ⊆ originalModelConvexCore M D.non_elementary := by
  intro y hy
  obtain ⟨c, hc, hy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q, hq⟩ := D.boundary_geodesic.2 c hc
  exact q.trace_subset_modelConvexCore D.non_elementary (hq.symm ▸ hy)

/-- Every lifted point of the actual closed geodesic frontier lies in the
closed Nielsen core of the unchanged original group. -/
theorem OriginalGeodesicBoundaryRegion.frontier_subset_closedNielsenCore
    (D : OriginalGeodesicBoundaryRegion M) :
    frontier D.region ⊆
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) := by
  intro z hz
  have hboundary : M.discCover z ∈ hubbardCurveUnion D.boundary :=
    (Set.ext_iff.mp D.frontier_eq z).mp hz
  have hcore : z ∈ M.discCover ⁻¹' originalModelConvexCore M D.non_elementary :=
    D.boundary_subset_modelConvexCore hboundary
  exact (Set.ext_iff.mp (M.preimage_modelConvexCore D.non_elementary) z).mp hcore

end LowDimensionalTopology.Geometry.Surfaces
