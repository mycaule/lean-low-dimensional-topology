module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleArea
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCoverAreaTransport

/-!
# Actual finite area of the original stabilizer region

The same lifted open interior commutes with the original double and the
stabilizer native disc covers. The existing density-area transport identifies
the two actual interior measures, and the proved finite double area bounds
it. The remaining original boundary is genuinely compact, so local finiteness
of the same stabilizer density measure gives finite closed-region area.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalBorderedHyperbolicInput U A)

local instance : MeasurableSpace (BoundaryDouble S (U : Set S)ᶜ) := borel _
local instance : BorelSpace (BoundaryDouble S (U : Set S)ᶜ) := ⟨rfl⟩
local instance : MeasurableSpace input.stabilizerSurface := borel _
local instance : BorelSpace input.stabilizerSurface := ⟨rfl⟩

/-- The original interior area is transported through the two actual covers
on the same lifted region; no complete metric on the open interior is used. -/
theorem OriginalBorderedHyperbolicInput.stabilizerInterior_area_finite :
    input.stabilizerModel.areaMeasure (range input.stabilizerInteriorInclusion) < ⊤ := by
  let q := boundaryDoubleInteriorSheet U true
  have hq : IsOpenEmbedding q := boundaryDoubleInteriorSheet_isOpenEmbedding U true
  let V := range q
  have hVo : IsOpen V := hq.isOpen_range
  let e : U ≃ₜ V := hq.isEmbedding.toHomeomorph
  let f : V → input.stabilizerSurface := input.stabilizerInteriorInclusion ∘ e.symm
  have hfe : IsOpenEmbedding f := input.stabilizerInteriorInclusion_isOpenEmbedding.comp e.symm.isOpenEmbedding
  let D := interior input.stabilizerRegion
  have hNimage : input.stabilizerModel.discCover '' D = range input.stabilizerInteriorInclusion :=
    input.stabilizerRegion_interior_image
  have hFcover (z : Hyperbolic.extendedUnitDisc) :
      input.stabilizerProjection (input.stabilizerModel.discCover z) =
        input.doubleHyperbolicModel.discCover z := rfl
  have hFq (u : U) : input.stabilizerProjection (input.stabilizerInteriorInclusion u) = q u :=
    input.stabilizerInclusion_projection u.val
  have hUV : ∀ z ∈ D, input.doubleHyperbolicModel.discCover z ∈ V := by
    intro z hz
    obtain ⟨u, hu⟩ := hNimage.subset ⟨z, hz, rfl⟩
    refine ⟨u, ?_⟩
    exact (hFq u).symm.trans ((congrArg input.stabilizerProjection hu).trans (hFcover z))
  have hsurj : V ⊆ input.doubleHyperbolicModel.discCover '' D := by
    rintro x ⟨u, hu⟩
    have hx : input.stabilizerInteriorInclusion u ∈ input.stabilizerModel.discCover '' D :=
      hNimage.symm.subset ⟨u, rfl⟩
    obtain ⟨z, hz, he⟩ := hx
    refine ⟨z, hz, ?_⟩
    exact (hFcover z).symm.trans
      ((congrArg input.stabilizerProjection he).trans ((hFq u).trans hu))
  have hsquare (z : D) : f ⟨input.doubleHyperbolicModel.discCover z.val, hUV z.val z.property⟩ =
      input.stabilizerModel.discCover z.val := by
    obtain ⟨u, hu⟩ := hNimage.subset ⟨z.val, z.property, rfl⟩
    have he : e u = ⟨input.doubleHyperbolicModel.discCover z.val, hUV z.val z.property⟩ := by
      apply Subtype.ext
      exact (hFq u).symm.trans ((congrArg input.stabilizerProjection hu).trans (hFcover z.val))
    change input.stabilizerInteriorInclusion (e.symm _) = _
    rw [← he, e.symm_apply_apply]
    exact hu
  have hμ := input.doubleHyperbolicModel.areaMeasure_comap_eq_of_discCover input.stabilizerModel
    V hVo f hfe D isOpen_interior hUV hsurj hsquare
  have heV := hVo.isOpenEmbedding_subtypeVal.measurableEmbedding
  have htotal := congrArg (fun μ : Measure V => μ univ) hμ
  rw [Measure.comap_apply _ heV.injective (fun _ => heV.measurableSet_image.mpr) _ MeasurableSet.univ,
    Measure.comap_apply _ hfe.injective (fun _ => hfe.measurableEmbedding.measurableSet_image.mpr)
      _ MeasurableSet.univ] at htotal
  have hrange : range f = range input.stabilizerInteriorInclusion := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e u, congrArg input.stabilizerInteriorInclusion (e.symm_apply_apply u)⟩
  have harea : input.doubleHyperbolicModel.areaMeasure V =
      input.stabilizerModel.areaMeasure (range input.stabilizerInteriorInclusion) := by
    simpa only [image_univ, Subtype.range_val, hrange] using htotal
  rw [← harea]
  exact (measure_mono (subset_univ V)).trans_lt input.doubleModel_area_finite

/-- The constructed closed original region has actual finite original area:
its interior transports through the true cover square, and its retained
boundary is the continuous image of the original compact boundary. -/
theorem OriginalBorderedHyperbolicInput.stabilizerRegion_area_finite :
    input.stabilizerModel.areaMeasure
      (input.stabilizerModel.discCover '' input.stabilizerRegion) < ⊤ := by
  have hbd : input.stabilizerModel.areaMeasure (input.stabilizerInclusion '' (U : Set S)ᶜ) < ⊤ :=
    input.stabilizerModel.areaMeasure_compact_lt_top
      (input.isCompact_originalBoundary.image input.stabilizerInclusion.continuous)
  have hsub : range input.stabilizerInclusion ⊆
      range input.stabilizerInteriorInclusion ∪ input.stabilizerInclusion '' (U : Set S)ᶜ := by
    rintro y ⟨s, rfl⟩
    by_cases hs : s ∈ U
    · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  rw [input.stabilizerRegion_image]
  exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨input.stabilizerInterior_area_finite, hbd⟩))

end LowDimensionalTopology.Geometry.Surfaces
