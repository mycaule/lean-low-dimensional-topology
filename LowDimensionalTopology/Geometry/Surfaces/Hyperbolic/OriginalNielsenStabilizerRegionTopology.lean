module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerSurface

/-!
# The true original interior and closed region in the stabilizer surface

The given half-plane charts prove density of the same original U in S.
In the literal double, the opposite interior accumulates at every seam
point, so each sheet has exactly its original U as interior. The actual
open subgroup projection then identifies the interior and closure of the
original image in the stabilizer surface, without a boundary certificate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
include input

/-- The actual half-plane charts force the given interior to be dense in the
same original bordered surface, including every retained boundary point. -/
theorem OriginalGeodesicBoundaryInput.closure_originalInterior :
    closure (U : Set S) = univ := by
  apply eq_univ_iff_forall.mpr
  intro s
  by_cases hs : s ∈ U
  · exact subset_closure hs
  · obtain ⟨e, he, hse⟩ := input.cover s
    let hne : e.source.Nonempty := ⟨s, hse⟩
    let E := input.doubleChart e he hne
    let x : BoundaryDouble S (U : Set S)ᶜ := Quotient.mk _ (true, s)
    have hxE : x ∈ E.source := by rw [input.doubleChart_source]; exact hse
    have hEx : E x = (e s).val := input.doubleChart_apply e he hne true s hse
    have hzero : (E x).re = 0 := by
      rw [hEx]
      exact le_antisymm (le_of_not_gt (fun h => hs ((input.interior_iff e he s hse).mpr h)))
        (e s).property
    apply mem_closure_iff.mpr
    intro V hV hsV
    let D : Set (BoundaryDouble S (U : Set S)ᶜ) := E.source ∩ boundaryDoubleBase ⁻¹' V
    have hD : IsOpen D := E.open_source.inter (hV.preimage boundaryDoubleBase_continuous)
    have hxD : x ∈ D := ⟨hxE, hsV⟩
    have hED : IsOpen (E '' D) := E.isOpen_image_of_subset_source hD inter_subset_left
    obtain ⟨b, hb, hpos⟩ := exists_positive_re_mem_open (E '' D) hED (E x)
      ⟨x, hxD, rfl⟩ hzero
    obtain ⟨y, hyD, hyb⟩ := hb
    have hypos : 0 < (E y).re := hyb.symm ▸ hpos
    obtain ⟨u, hyu, _hue⟩ := input.doubleChart_positive_point e he hne y hyD.1 hypos
    refine ⟨u.val, ?_, u.property⟩
    have hyV := hyD.2
    rw [hyu] at hyV
    exact hyV

/-- Either full literal sheet is closed, as the fixed set of its actual
continuous projection from the boundary double. -/
theorem OriginalGeodesicBoundaryInput.isClosed_doubleSheet (b : Bool) :
    IsClosed (range (fun s : S =>
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ))) := by
  let := input.doubleMetric
  let q : S → BoundaryDouble S (U : Set S)ᶜ := Quotient.mk _ ∘ Prod.mk b
  have hq : Continuous q := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have heq : range q = {x | q (boundaryDoubleBase x) = x} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      rfl
    · intro hx
      exact ⟨boundaryDoubleBase x, hx⟩
  change IsClosed (range q)
  rw [heq]
  exact isClosed_eq (hq.comp boundaryDoubleBase_continuous) continuous_id

/-- The closure of the original open interior in either sheet is precisely
that same full original sheet, rather than the whole double. -/
theorem OriginalGeodesicBoundaryInput.closure_doubleInteriorSheet (b : Bool) :
    closure (range (boundaryDoubleInteriorSheet U b)) =
      range (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) : BoundaryDouble S (U : Set S)ᶜ)) := by
  let q : S → BoundaryDouble S (U : Set S)ᶜ := Quotient.mk _ ∘ Prod.mk b
  have hq : Continuous q := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have himage : q '' (U : Set S) = range (boundaryDoubleInteriorSheet U b) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
  apply le_antisymm
  · apply closure_minimal
    · rintro x ⟨u, rfl⟩
      exact ⟨u.val, rfl⟩
    · exact input.isClosed_doubleSheet b
  · have h := image_closure_subset_closure_image hq (s := (U : Set S))
    rw [input.closure_originalInterior, image_univ, himage] at h
    exact h

/-- A boundary point of one literal sheet cannot become an interior point
of that sheet: the opposite original interior actually accumulates there. -/
theorem OriginalGeodesicBoundaryInput.interior_doubleSheet :
    interior (range (fun s : S =>
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))) =
      range (boundaryDoubleInteriorSheet U true) := by
  let P : Set (BoundaryDouble S (U : Set S)ᶜ) := range (fun s : S =>
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))
  let Q : Set (BoundaryDouble S (U : Set S)ᶜ) := range (boundaryDoubleInteriorSheet U false)
  have hdis : Disjoint P Q := by
    apply disjoint_left.mpr
    rintro x ⟨s, hs⟩ ⟨u, hu⟩
    have h := Quotient.exact (hu.trans hs.symm)
    exact h.2.elim Bool.noConfusion (fun hB => hB u.property)
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs⟩ := interior_subset hx
    by_cases hsu : s ∈ U
    · exact ⟨⟨s, hsu⟩, hs⟩
    · have he : (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, s) :
          BoundaryDouble S (U : Set S)ᶜ) = x :=
        (show (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, s) :
          BoundaryDouble S (U : Set S)ᶜ) = Quotient.mk _ (true, s) from
            Quotient.sound ⟨rfl, Or.inr hsu⟩).trans hs
      have hxcl : x ∈ closure Q := by
        rw [input.closure_doubleInteriorSheet false]
        exact ⟨s, he⟩
      obtain ⟨y, hyI, hyQ⟩ := mem_closure_iff.mp hxcl (interior P) isOpen_interior hx
      exact False.elim (disjoint_left.mp hdis (interior_subset hyI) hyQ)
  · apply interior_maximal
    · rintro x ⟨u, rfl⟩
      exact ⟨u.val, rfl⟩
    · exact (boundaryDoubleInteriorSheet_isOpenEmbedding U true).isOpen_range

/-- The image of every original point is closed in the same stabilizer
surface, as the fixed locus of its actual continuous retraction. -/
theorem OriginalGeodesicBoundaryInput.isClosed_stabilizerInclusion_range :
    IsClosed (range input.stabilizerInclusion) := by
  let := input.stabilizerRiemannSurface.t2Space
  have heq : range input.stabilizerInclusion =
      {y | input.stabilizerInclusion (input.stabilizerRetraction y) = y} := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact congrArg input.stabilizerInclusion (input.stabilizerRetraction_inclusion s)
    · intro hy
      exact ⟨input.stabilizerRetraction y, hy⟩
  rw [heq]
  exact isClosed_eq (input.stabilizerInclusion.continuous.comp input.stabilizerRetraction.continuous)
    continuous_id

/-- The interior of the same included original surface is exactly the given
original analytic interior. Openness is transported through the actual
subgroup covering projection, so boundary points cannot be added. -/
theorem OriginalGeodesicBoundaryInput.interior_stabilizerInclusion_range :
    interior (range input.stabilizerInclusion) = range input.stabilizerInteriorInclusion := by
  let P : Set (BoundaryDouble S (U : Set S)ᶜ) := range (fun s : S =>
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))
  have hF : IsOpenMap input.stabilizerProjection :=
    (pantsNielsenExtensionProjection_isLocalHomeomorph input.doubleHyperbolicModel P
      input.doubleOriginalDiscAnchor).isOpenMap
  apply le_antisymm
  · intro y hy
    obtain ⟨s, hs⟩ := interior_subset hy
    have himage : input.stabilizerProjection '' interior (range input.stabilizerInclusion) ⊆ P := by
      rintro z ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := interior_subset hw
      exact ⟨t, (input.stabilizerInclusion_projection t).symm⟩
    have hFy : input.stabilizerProjection y ∈ interior P :=
      interior_maximal himage (hF _ isOpen_interior) ⟨y, hy, rfl⟩
    change input.stabilizerProjection y ∈ interior (range (fun s : S =>
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))) at hFy
    rw [input.interior_doubleSheet] at hFy
    obtain ⟨u, hu⟩ := hFy
    have hsproj : input.stabilizerProjection y =
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) :
          BoundaryDouble S (U : Set S)ᶜ) := by
      rw [← hs, input.stabilizerInclusion_projection]
    have hus : u.val = s := (Quotient.exact (hu.trans hsproj)).1
    refine ⟨u, ?_⟩
    change input.stabilizerInclusion u.val = y
    rw [hus]
    exact hs
  · apply interior_maximal
    · rintro y ⟨u, rfl⟩
      exact ⟨u.val, rfl⟩
    · exact input.stabilizerInteriorInclusion_isOpenEmbedding.isOpen_range

/-- Closing the given complex interior adds exactly the retained original
boundary, not any of the genuine exterior of the stabilizer surface. -/
theorem OriginalGeodesicBoundaryInput.closure_stabilizerInteriorInclusion_range :
    closure (range input.stabilizerInteriorInclusion) = range input.stabilizerInclusion := by
  have himage : input.stabilizerInclusion '' (U : Set S) =
      range input.stabilizerInteriorInclusion := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.val, u.property, rfl⟩
  apply le_antisymm
  · apply closure_minimal
    · rintro y ⟨u, rfl⟩
      exact ⟨u.val, rfl⟩
    · exact input.isClosed_stabilizerInclusion_range
  · have h := image_closure_subset_closure_image input.stabilizerInclusion.continuous
      (s := (U : Set S))
    rw [input.closure_originalInterior, image_univ, himage] at h
    exact h

theorem OriginalGeodesicBoundaryInput.stabilizerInclusion_range_regular_closed :
    closure (interior (range input.stabilizerInclusion)) = range input.stabilizerInclusion := by
  rw [input.interior_stabilizerInclusion_range, input.closure_stabilizerInteriorInclusion_range]

end LowDimensionalTopology.Geometry.Surfaces
