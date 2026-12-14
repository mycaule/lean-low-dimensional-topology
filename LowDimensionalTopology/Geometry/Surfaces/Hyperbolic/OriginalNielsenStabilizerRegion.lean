module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerRegionTopology
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalModelConvexCore

/-!
# The actual closed convex original region of the stabilizer model

The region is the original selected closed lift, expressed in the same native
disc coordinate. Its exact stabilizer quotient image is the same supplied S,
and the given U is precisely its projected interior. The constructed fold
range proves its actual convexity; openness of the real covering transports
closure and interior. Finite boundary, area, group, and funnel obligations
remain independent and are not assumed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

local notation "M₀" => input.doubleHyperbolicModel
local notation "P₀" => range (fun s : S =>
  (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))
local notation "E₀" => (cayleyHomeomorph.trans discFiniteHomeomorph.symm)

/-- The same actual closed convex lift, in the native original disc. -/
def OriginalGeodesicBoundaryInput.stabilizerRegion : Set extendedUnitDisc :=
  connectedComponentIn ((M₀).discCover ⁻¹' P₀) input.doubleOriginalDiscAnchor.val

/-- No new region is selected: this is the image of the constructed fold range. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_eq_cayley_image :
    input.stabilizerRegion = E₀ '' input.doubleOriginalLift :=
  input.doubleOriginalLift_discCoordinate.symm

/-- Its projection is exactly every point of the same original bordered S. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_image :
    input.stabilizerModel.discCover '' input.stabilizerRegion = range input.stabilizerInclusion := by
  rw [input.stabilizerRegion_eq_cayley_image, image_image]
  apply le_antisymm
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨input.doubleOriginalLiftProjection ⟨z, hz⟩, input.stabilizerInclusion_lift ⟨z, hz⟩⟩
  · rintro y ⟨s, rfl⟩
    obtain ⟨z, hz⟩ := input.doubleOriginalLiftProjection_isQuotientMap.surjective s
    refine ⟨z.val, z.property, ?_⟩
    exact (input.stabilizerInclusion_lift z).symm.trans (congrArg input.stabilizerInclusion hz)

/-- The quotient kernel is the original S image, even though S is closed. -/
theorem OriginalGeodesicBoundaryInput.stabilizerKernel_eq_range :
    pantsNielsenKernel M₀ P₀ input.doubleOriginalDiscAnchor = range input.stabilizerInclusion := by
  rw [← pantsNielsenExtensionModel_component_image M₀ P₀ input.doubleOriginalDiscAnchor]
  exact input.stabilizerRegion_image

/-- The whole preimage is the same single lift, not additional translates. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_preimage :
    input.stabilizerModel.discCover ⁻¹' range input.stabilizerInclusion = input.stabilizerRegion := by
  rw [← input.stabilizerKernel_eq_range]
  exact pantsNielsenExtensionModel_preimage_kernel M₀ P₀ input.doubleOriginalDiscAnchor

/-- The original complex interior is the actual image of the region interior. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_interior_image :
    input.stabilizerModel.discCover '' interior input.stabilizerRegion =
      range input.stabilizerInteriorInclusion := by
  have he := input.stabilizerModel.discCover_covering.isLocalHomeomorph.isOpenMap.preimage_interior_eq_interior_preimage
    input.stabilizerModel.discCover_covering.continuous (s := range input.stabilizerInclusion)
  rw [input.stabilizerRegion_preimage, input.interior_stabilizerInclusion_range] at he
  rw [← he]
  exact input.stabilizerModel.discCover_surjective.image_preimage _

/-- The actual region is regular closed because the original boundary is
precisely the closure added to its original complex interior. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_regular_closed :
    closure (interior input.stabilizerRegion) = input.stabilizerRegion := by
  have hF := input.stabilizerModel.discCover_covering.isLocalHomeomorph.isOpenMap
  have hc := input.stabilizerModel.discCover_covering.continuous
  rw [← input.stabilizerRegion_preimage, ← hF.preimage_interior_eq_interior_preimage hc,
    ← hF.preimage_closure_eq_closure_preimage hc, input.stabilizerInclusion_range_regular_closed]

/-- At least one original interior point is forced by the actual charts and
the nonempty retained boundary, so the region interior really is nonempty. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_interior_nonempty :
    (interior input.stabilizerRegion).Nonempty := by
  obtain ⟨s, _hs⟩ := input.boundary_nonempty
  have hcl : (closure (U : Set S)).Nonempty := by rw [input.closure_originalInterior]; exact ⟨s, trivial⟩
  obtain ⟨u, hu⟩ := hcl.of_closure
  have hU : (range input.stabilizerInteriorInclusion).Nonempty := ⟨_, ⟨⟨u, hu⟩, rfl⟩⟩
  rw [← input.stabilizerRegion_interior_image] at hU
  exact hU.of_image

/-- The exact original stabilizer preserves the same native region. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_invariant
    (g : input.stabilizerModel.group) (z : extendedUnitDisc) (hz : z ∈ input.stabilizerRegion) :
    (⟨g • z.val, input.stabilizerModel.invariant g z.val z.property⟩ : extendedUnitDisc) ∈
      input.stabilizerRegion :=
  pantsNielsenStabilizer_component_invariant M₀ P₀ input.doubleOriginalDiscAnchor g hz

/-- Actual Cayley coordinates identify the same convex set with its native
finite-disc carrier. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_finite_image :
    discFiniteHomeomorph '' input.stabilizerRegion = halfPlaneToDisc '' input.doubleOriginalLift := by
  rw [input.stabilizerRegion_eq_cayley_image, image_image]
  congr 1
  funext z
  exact discFiniteHomeomorph.apply_symm_apply (cayleyHomeomorph z)

/-- The convexity in the original extension contract is for this actual
sphere carrier of its actual region interior. -/
theorem OriginalGeodesicBoundaryInput.stabilizerRegion_convex :
    (originalHyperbolicDiscGroup input.stabilizerModel).asFuchsianDisc.HyperbolicallyConvex
      (Subtype.val '' interior input.stabilizerRegion) := by
  have hc : DiscHConvex (discFiniteHomeomorph '' input.stabilizerRegion) := by
    erw [input.stabilizerRegion_finite_image]
    exact (hConvex_iff_cayley_discHConvex _).mp input.doubleOriginalLift_hConvex
  have hint : discFiniteHomeomorph '' interior input.stabilizerRegion =
      interior (discFiniteHomeomorph '' input.stabilizerRegion) :=
    discFiniteHomeomorph.image_interior _
  have he : extendedDiscPoint '' (discFiniteHomeomorph '' interior input.stabilizerRegion) =
      Subtype.val '' interior input.stabilizerRegion := by
    erw [image_image]
    congr 1
    funext u
    exact discFiniteChart_coe u
  rw [← he]
  apply ((originalHyperbolicDiscGroup input.stabilizerModel).asFuchsianDisc.hyperbolicallyConvex_disc rfl _).mpr
  erw [hint]
  exact hc.interior

/-- The given S has a true homeomorphism onto the actual projected region,
with its inclusion into the same stabilizer surface pointwise unchanged. -/
def OriginalGeodesicBoundaryInput.stabilizerOriginal :
    S ≃ₜ (input.stabilizerModel.discCover '' input.stabilizerRegion) :=
  input.stabilizerInclusion_isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr input.stabilizerRegion_image.symm)

theorem OriginalGeodesicBoundaryInput.stabilizerOriginal_eq (s : S) :
    (input.stabilizerOriginal s).val = input.stabilizerInclusion s := rfl

end LowDimensionalTopology.Geometry.Surfaces
