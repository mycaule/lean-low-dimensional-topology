module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenExtension

/-!
# The whole-group Nielsen core lies in the original convex region

Minimality of the genuine Nielsen region applies to the nonempty invariant
convex interior. Taking closures gives one inclusion in the original region
identity and places the whole closed core inside the original embedded surface.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Fuchsian Hyperbolic Mobius

variable {Y : Type} [TopologicalSpace Y] {RY : RiemannSurface Y}
variable {M : HyperbolicSurfaceModel RY}

/-- The same group's Nielsen region lies in the actual convex interior. -/
theorem OriginalGeodesicBoundaryRegion.nielsenCore_subset_interior
    (D : OriginalGeodesicBoundaryRegion M) :
    fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary ⊆
      interior D.region := by
  change (Subtype.val ⁻¹'
    (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion D.non_elementary :
      Set extendedUnitDisc) ⊆ interior D.region
  have hinterior (g : M.group) (z : extendedUnitDisc) (hz : z ∈ interior D.region) :
      (⟨g • z.val, M.invariant g z.val z.property⟩ : extendedUnitDisc) ∈
        interior D.region := by
    let f : extendedUnitDisc → extendedUnitDisc := fun w =>
      ⟨g⁻¹ • w.val, M.invariant g⁻¹ w.val w.property⟩
    have hf : Continuous f :=
      ((mobiusBoundaryHomeomorph (g⁻¹ : M.group).val).continuous.comp
        continuous_subtype_val).subtype_mk _
    have hsub : f ⁻¹' interior D.region ⊆ D.region := by
      intro w hw
      have h := D.invariant g (f w) (interior_subset hw)
      simpa only [f, smul_inv_smul] using h
    have hz' : (⟨g • z.val, M.invariant g z.val z.property⟩ : extendedUnitDisc) ∈
        f ⁻¹' interior D.region := by
      simpa only [mem_preimage, f, inv_smul_smul] using hz
    exact interior_maximal hsub (isOpen_interior.preimage hf) hz'
  let P := originalHyperbolicDiscGroup M
  have hminimal : P.asFuchsianDisc.nielsenRegion D.non_elementary ⊆
      Subtype.val '' interior D.region := by
    apply (P.asFuchsianDisc.nielsenRegion_isLeast_nonempty_open_invariant_convex
      D.non_elementary).2
    refine ⟨?_, D.interior_nonempty.image _, ?_, D.convex, ?_⟩
    · rintro _ ⟨z, _hz, rfl⟩
      exact z.property
    · exact P.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    · rintro g _ ⟨z, hz, rfl⟩
      exact ⟨⟨g • z.val, M.invariant g z.val z.property⟩, hinterior g z hz, rfl⟩
  intro z hz
  obtain ⟨w, hw, hweq⟩ := hminimal hz
  have hwz : w = z := Subtype.ext hweq
  simpa only [hwz] using hw

/-- Regular closedness retains every point of the same group's closed core. -/
theorem OriginalGeodesicBoundaryRegion.closedNielsenCore_subset
    (D : OriginalGeodesicBoundaryRegion M) :
    closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) ⊆
      D.region := by
  change closure (Subtype.val ⁻¹'
    (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion D.non_elementary :
      Set extendedUnitDisc) ⊆ D.region
  have h : (Subtype.val ⁻¹'
      (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion D.non_elementary :
        Set extendedUnitDisc) ⊆ interior D.region := D.nielsenCore_subset_interior
  exact (closure_mono h).trans_eq D.regular_closed

/-- The actual whole-group closed core is contained in the image of the
unchanged original surface, without assuming the remaining reverse inclusion. -/
theorem OriginalNielsenExtension.modelConvexCore_subset_range_inclusion
    {S : Type} [TopologicalSpace S]
    {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
    {input : OriginalBorderedHyperbolicInput U A}
    (D : OriginalNielsenExtension input M) :
    originalModelConvexCore M D.non_elementary ⊆ Set.range D.inclusion := by
  intro y hy
  change M.homeomorph y ∈
    mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) ''
      closure (fuchsianNielsenCore (originalHyperbolicDiscGroup M) D.non_elementary) at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have hproj : M.discCover z = y := by
    change M.homeomorph.symm
      (mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant) z) = y
    rw [hzy, M.homeomorph.symm_apply_apply]
  have hyRegion : y ∈ M.discCover '' D.region :=
    ⟨z, D.toOriginalGeodesicBoundaryRegion.closedNielsenCore_subset hz, hproj⟩
  obtain ⟨s, hs⟩ := D.original.surjective ⟨y, hyRegion⟩
  exact ⟨s, (D.inclusion_eq s).trans (congrArg Subtype.val hs)⟩

end LowDimensionalTopology.Geometry.Surfaces
