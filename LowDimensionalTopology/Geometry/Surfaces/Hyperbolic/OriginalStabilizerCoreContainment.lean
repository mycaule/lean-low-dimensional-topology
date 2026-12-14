module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerRegion

/-! Minimality of the actual Nielsen region places the whole group's core
inside the original stabilizer region. Only the actual complete geodesic
boundary geometry and non-elementarity enter this inclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open Fuchsian Hyperbolic Mobius

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

/-- The same group's genuine open Nielsen core lies in the actual convex
interior of the original region, before any finite-type or area assumption. -/
theorem OriginalGeodesicBoundaryInput.stabilizerNielsenCore_subset_interior
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group) :
    fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE ⊆
      interior input.stabilizerRegion := by
  let M := input.stabilizerModel
  change (Subtype.val ⁻¹'
    (originalHyperbolicDiscGroup M).asFuchsianDisc.nielsenRegion hNE :
      Set extendedUnitDisc) ⊆ interior input.stabilizerRegion
  have hinterior (g : M.group) (z : extendedUnitDisc)
      (hz : z ∈ interior input.stabilizerRegion) :
      (⟨g • z.val, M.invariant g z.val z.property⟩ : extendedUnitDisc) ∈
        interior input.stabilizerRegion := by
    let f : extendedUnitDisc → extendedUnitDisc := fun w =>
      ⟨g⁻¹ • w.val, M.invariant g⁻¹ w.val w.property⟩
    have hf : Continuous f :=
      ((mobiusBoundaryHomeomorph (g⁻¹ : M.group).val).continuous.comp
        continuous_subtype_val).subtype_mk _
    have hsub : f ⁻¹' interior input.stabilizerRegion ⊆ input.stabilizerRegion := by
      intro w hw
      have h := input.stabilizerRegion_invariant g (f w) (interior_subset hw)
      simpa only [f, smul_inv_smul] using h
    have hz' : (⟨g • z.val, M.invariant g z.val z.property⟩ : extendedUnitDisc) ∈
        f ⁻¹' interior input.stabilizerRegion := by
      simpa only [mem_preimage, f, inv_smul_smul] using hz
    exact interior_maximal hsub (isOpen_interior.preimage hf) hz'
  let P := originalHyperbolicDiscGroup M
  have hminimal : P.asFuchsianDisc.nielsenRegion hNE ⊆
      Subtype.val '' interior input.stabilizerRegion := by
    apply (P.asFuchsianDisc.nielsenRegion_isLeast_nonempty_open_invariant_convex hNE).2
    refine ⟨?_, input.stabilizerRegion_interior_nonempty.image _, ?_,
      input.stabilizerRegion_convex, ?_⟩
    · rintro _ ⟨z, _hz, rfl⟩
      exact z.property
    · exact P.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    · rintro g _ ⟨z, hz, rfl⟩
      exact ⟨⟨g • z.val, M.invariant g z.val z.property⟩, hinterior g z hz, rfl⟩
  intro z hz
  obtain ⟨w, hw, hweq⟩ := hminimal hz
  have hwz : w = z := Subtype.ext hweq
  simpa only [hwz] using hw

/-- Regular closedness keeps every point of the actual same-group closed
core inside the original region. No funnel or finite-area premise is used. -/
theorem OriginalGeodesicBoundaryInput.stabilizerClosedCore_subset_region
    (hNE : DiscreteGroups.IsNonElementary input.stabilizerModel.group) :
    closure (fuchsianNielsenCore (originalHyperbolicDiscGroup input.stabilizerModel) hNE) ⊆
      input.stabilizerRegion :=
  (closure_mono (input.stabilizerNielsenCore_subset_interior hNE)).trans_eq
    input.stabilizerRegion_regular_closed

end LowDimensionalTopology.Geometry.Surfaces
