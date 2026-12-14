module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleHyperbolicModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleFoldLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.Contractible

/-!
# The exact closed-lift stabilizer quotient is the same original bordered surface

Here the ambient set is the literal double's closed positive original sheet.
The generic selected-component API is used with this very closed set; no pants,
openness, or compactness assumption is introduced. The constructed fold gives
quotient descent to the same original S, and actual Cayley coordinates retain
the pointwise original covering projection. Its exact Mobius stabilizer orbits
are precisely the original-S fibers, giving a genuine quotient homeomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S] (U : TopologicalSpace.Opens S)

theorem originalBoundaryDoubleBase_isQuotientMap :
    IsQuotientMap (boundaryDoubleBase (B := (U : Set S)ᶜ)) := by
  let q : S → BoundaryDouble S (U : Set S)ᶜ :=
    fun s => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s)
  have hq : Continuous q := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  apply IsQuotientMap.of_comp hq boundaryDoubleBase_continuous
  change IsQuotientMap (id : S → S)
  exact IsQuotientMap.id

variable {U} {A : RiemannAtlas U} (input : OriginalGeodesicBoundaryInput U A)

/-- Projection from the same actual connected closed lift to the same original S. -/
def OriginalGeodesicBoundaryInput.doubleOriginalLiftProjection : C(input.doubleOriginalLift, S) :=
  ⟨fun z => boundaryDoubleBase (input.doubleHalfPlaneCover z.val),
    boundaryDoubleBase_continuous.comp
      (input.doubleHalfPlaneCover_isCoveringMap.continuous.comp continuous_subtype_val)⟩

theorem OriginalGeodesicBoundaryInput.doubleOriginalLiftProjection_sheet
    (z : input.doubleOriginalLift) :
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ)
      (true, input.doubleOriginalLiftProjection z) : BoundaryDouble S (U : Set S)ᶜ) =
        input.doubleHalfPlaneCover z.val :=
  connectedComponentIn_subset _ _ z.property

/-- Corestriction of the constructed fold lift to its proved actual range. -/
def OriginalGeodesicBoundaryInput.doubleFoldToOriginalLift : C(ℍ, input.doubleOriginalLift) :=
  ⟨fun z => ⟨input.doubleFoldLift z, input.doubleFoldLift_range_subset_component ⟨z, rfl⟩⟩,
    input.doubleFoldLift.continuous.subtype_mk _⟩

theorem OriginalGeodesicBoundaryInput.doubleOriginalLiftProjection_fold (z : ℍ) :
    input.doubleOriginalLiftProjection (input.doubleFoldToOriginalLift z) =
      boundaryDoubleBase (input.doubleHalfPlaneCover z) := by
  change boundaryDoubleBase (input.doubleHalfPlaneCover (input.doubleFoldLift z)) = _
  rw [input.doubleFoldLift_commutes]
  rfl

/-- The real fold retraction makes the original lift projection a quotient map.
No openness or compactness of the retained-boundary S is assumed. -/
theorem OriginalGeodesicBoundaryInput.doubleOriginalLiftProjection_isQuotientMap :
    IsQuotientMap input.doubleOriginalLiftProjection := by
  apply IsQuotientMap.of_comp input.doubleFoldToOriginalLift.continuous
    input.doubleOriginalLiftProjection.continuous
  have heq : input.doubleOriginalLiftProjection ∘ input.doubleFoldToOriginalLift =
      boundaryDoubleBase ∘ input.doubleHalfPlaneCover :=
    funext input.doubleOriginalLiftProjection_fold
  rw [heq]
  exact (originalBoundaryDoubleBase_isQuotientMap U).comp
    (input.doubleHalfPlaneCover_isCoveringMap.isQuotientMap input.doubleHalfPlaneCover_surjective)

theorem OriginalGeodesicBoundaryInput.doubleOriginalLiftProjection_fiber
    (z w : input.doubleOriginalLift) :
    input.doubleOriginalLiftProjection z = input.doubleOriginalLiftProjection w ↔
      input.doubleHalfPlaneCover z.val = input.doubleHalfPlaneCover w.val := by
  constructor
  · intro h
    exact (input.doubleOriginalLiftProjection_sheet z).symm.trans
      ((congrArg (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) h).trans
          (input.doubleOriginalLiftProjection_sheet w))
  · exact congrArg boundaryDoubleBase

theorem OriginalGeodesicBoundaryInput.doubleOriginalLift_contractible :
    ContractibleSpace input.doubleOriginalLift :=
  input.doubleOriginalLift_hConvex.contractibleSpace input.doubleOriginalLift_nonempty

open Hyperbolic Mobius DiscreteGroups

local notation "M₀" => input.doubleHyperbolicModel
local notation "P₀" => range (fun s : S =>
  (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ))
local notation "E₀" => (cayleyHomeomorph.trans discFiniteHomeomorph.symm)

/-- An anchor in the original closed positive sheet, in the very same native disc cover. -/
def OriginalGeodesicBoundaryInput.doubleOriginalDiscAnchor : (M₀).discCover ⁻¹' P₀ := by
  refine ⟨E₀ input.doubleFoldLiftAnchor, ?_⟩
  change (M₀).halfPlaneCover input.doubleFoldLiftAnchor ∈ P₀
  rw [input.doubleHyperbolicModel_halfPlaneCover]
  exact (originalBoundaryDoubleFold_fixed_iff U _).mp input.doubleFoldLiftAnchor_positive

/-- The actual Cayley coordinate transports the fold-range component to the
original model's literal connected preimage of the same closed positive sheet. -/
theorem OriginalGeodesicBoundaryInput.doubleOriginalLift_discCoordinate :
    E₀ '' input.doubleOriginalLift =
      connectedComponentIn ((M₀).discCover ⁻¹' P₀) input.doubleOriginalDiscAnchor.val := by
  have hA : E₀ '' input.doublePositiveLiftSet = (M₀).discCover ⁻¹' P₀ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (M₀).halfPlaneCover z ∈ P₀
      rw [input.doubleHyperbolicModel_halfPlaneCover]
      exact (originalBoundaryDoubleFold_fixed_iff U _).mp hz
    · intro hw
      refine ⟨(E₀).symm w, ?_, (E₀).apply_symm_apply w⟩
      apply (originalBoundaryDoubleFold_fixed_iff U _).mpr
      rw [← input.doubleHyperbolicModel_halfPlaneCover]
      change (M₀).discCover (E₀ ((E₀).symm w)) ∈ P₀
      rwa [(E₀).apply_symm_apply]
  have ha : input.doubleFoldLiftAnchor ∈ input.doublePositiveLiftSet := input.doubleFoldLiftAnchor_positive
  have h := (E₀).image_connectedComponentIn ha
  change E₀ '' input.doubleOriginalLift =
    connectedComponentIn (E₀ '' input.doublePositiveLiftSet) (E₀ input.doubleFoldLiftAnchor) at h
  rw [hA] at h
  exact h

def OriginalGeodesicBoundaryInput.doubleOriginalLiftDiscHomeomorph :
    input.doubleOriginalLift ≃ₜ
      connectedComponentIn ((M₀).discCover ⁻¹' P₀) input.doubleOriginalDiscAnchor.val :=
  ((E₀).isEmbedding.homeomorphImage input.doubleOriginalLift).trans
    (Homeomorph.setCongr input.doubleOriginalLift_discCoordinate)

/-- The generic selected-component API has no pants or openness hypotheses:
here its P is precisely the original double's closed positive sheet. -/
def OriginalGeodesicBoundaryInput.doubleOriginalStableSubset : MobiusStableSubset
    (unitDiscMobiusInvariantDomain input.doubleHyperbolicModel.group input.doubleHyperbolicModel.invariant) :=
  ⟨pantsNielsenLiftCarrier M₀ P₀ input.doubleOriginalDiscAnchor,
    pantsNielsenLiftCarrier_subset M₀ P₀ input.doubleOriginalDiscAnchor,
    pantsNielsenLiftCarrier_stable M₀ P₀ input.doubleOriginalDiscAnchor⟩

def OriginalGeodesicBoundaryInput.doubleOriginalLiftSphereHomeomorph :
    input.doubleOriginalLift ≃ₜ input.doubleOriginalStableSubset.carrier :=
  input.doubleOriginalLiftDiscHomeomorph.trans
    (IsEmbedding.subtypeVal.homeomorphImage
      (connectedComponentIn ((M₀).discCover ⁻¹' P₀) input.doubleOriginalDiscAnchor.val))

theorem OriginalGeodesicBoundaryInput.doubleOriginalLiftSphereHomeomorph_apply
    (z : input.doubleOriginalLift) :
    (input.doubleOriginalLiftSphereHomeomorph z).val = (E₀ z.val).val := rfl

/-- The original projection read on the identical sphere carrier of the chosen disc lift. -/
def OriginalGeodesicBoundaryInput.doubleOriginalSphereProjection :
    C(input.doubleOriginalStableSubset.carrier, S) :=
  input.doubleOriginalLiftProjection.comp
    ⟨input.doubleOriginalLiftSphereHomeomorph.symm, input.doubleOriginalLiftSphereHomeomorph.symm.continuous⟩

theorem OriginalGeodesicBoundaryInput.doubleOriginalSphereProjection_isQuotientMap :
    IsQuotientMap input.doubleOriginalSphereProjection := by
  change IsQuotientMap (input.doubleOriginalLiftProjection ∘ input.doubleOriginalLiftSphereHomeomorph.symm)
  exact input.doubleOriginalLiftProjection_isQuotientMap.comp
    input.doubleOriginalLiftSphereHomeomorph.symm.isQuotientMap

/-- Its native disc projection is exactly the same original positive-sheet point. -/
theorem OriginalGeodesicBoundaryInput.doubleOriginalSphereProjection_cover
    (z : input.doubleOriginalStableSubset.carrier) :
    (M₀).discCover ⟨z.val, input.doubleOriginalStableSubset.subset_domain z.property⟩ =
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ)
        (true, input.doubleOriginalSphereProjection z) : BoundaryDouble S (U : Set S)ᶜ) := by
  obtain ⟨u, rfl⟩ := input.doubleOriginalLiftSphereHomeomorph.surjective z
  have hpoint : (⟨(input.doubleOriginalLiftSphereHomeomorph u).val,
      input.doubleOriginalStableSubset.subset_domain (input.doubleOriginalLiftSphereHomeomorph u).property⟩ :
        extendedUnitDisc) = E₀ u.val :=
    Subtype.ext (input.doubleOriginalLiftSphereHomeomorph_apply u)
  have hp : input.doubleOriginalSphereProjection (input.doubleOriginalLiftSphereHomeomorph u) =
      input.doubleOriginalLiftProjection u := by
    change input.doubleOriginalLiftProjection
      (input.doubleOriginalLiftSphereHomeomorph.symm (input.doubleOriginalLiftSphereHomeomorph u)) = _
    rw [input.doubleOriginalLiftSphereHomeomorph.symm_apply_apply]
  rw [hpoint, hp]
  change (M₀).halfPlaneCover u.val = _
  rw [input.doubleHyperbolicModel_halfPlaneCover]
  exact (input.doubleOriginalLiftProjection_sheet u).symm

theorem OriginalGeodesicBoundaryInput.doubleOriginalSphereProjection_fiber
    (z w : input.doubleOriginalStableSubset.carrier) :
    input.doubleOriginalSphereProjection z = input.doubleOriginalSphereProjection w ↔
      (M₀).discCover ⟨z.val, input.doubleOriginalStableSubset.subset_domain z.property⟩ =
        (M₀).discCover ⟨w.val, input.doubleOriginalStableSubset.subset_domain w.property⟩ := by
  constructor
  · intro h
    exact (input.doubleOriginalSphereProjection_cover z).trans
      ((congrArg (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)) h).trans
          (input.doubleOriginalSphereProjection_cover w).symm)
  · intro h
    have hq := (input.doubleOriginalSphereProjection_cover z).symm.trans
      (h.trans (input.doubleOriginalSphereProjection_cover w))
    exact (Quotient.exact hq).1

/-- The exact stabilizer orbit relation has exactly the actual original-S fibers. -/
theorem OriginalGeodesicBoundaryInput.doubleOriginalStableSubset_orbitRel_iff
    (z w : input.doubleOriginalStableSubset.carrier) :
    (MulAction.orbitRel input.doubleOriginalStableSubset.stabilizer ExtendedComplex).comap
      (Subtype.val : input.doubleOriginalStableSubset.carrier → ExtendedComplex) z w ↔
        input.doubleOriginalSphereProjection z = input.doubleOriginalSphereProjection w := by
  have hproj :
      mobiusDiscRangeProjection
        (unitDiscMobiusInvariantDomain input.doubleHyperbolicModel.group input.doubleHyperbolicModel.invariant)
        input.doubleOriginalStableSubset.carrier input.doubleOriginalStableSubset.subset_domain z =
      mobiusDiscRangeProjection
        (unitDiscMobiusInvariantDomain input.doubleHyperbolicModel.group input.doubleHyperbolicModel.invariant)
        input.doubleOriginalStableSubset.carrier input.doubleOriginalStableSubset.subset_domain w ↔
        (M₀).discCover ⟨z.val, input.doubleOriginalStableSubset.subset_domain z.property⟩ =
          (M₀).discCover ⟨w.val, input.doubleOriginalStableSubset.subset_domain w.property⟩ := by
    constructor
    · intro h
      exact congrArg (M₀).homeomorph.symm (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext ((M₀).homeomorph.symm.injective h)
  exact (input.doubleOriginalStableSubset.orbitRel_iff_projection_eq z w).trans
    (hproj.trans (input.doubleOriginalSphereProjection_fiber z w).symm)

/-- The genuine quotient of the actual closed lift by its exact original Mobius
stabilizer is the same original S, without replacing it by an open or compact carrier. -/
def OriginalGeodesicBoundaryInput.doubleOriginalStabilizerQuotientHomeomorph :
    input.doubleOriginalStableSubset.Quotient ≃ₜ S :=
  (Homeomorph.Quotient.congrRight input.doubleOriginalStableSubset_orbitRel_iff).trans
    input.doubleOriginalSphereProjection_isQuotientMap.homeomorph

theorem OriginalGeodesicBoundaryInput.doubleOriginalStabilizerQuotientHomeomorph_mk
    (z : input.doubleOriginalStableSubset.carrier) :
    input.doubleOriginalStabilizerQuotientHomeomorph (Quotient.mk _ z) =
      input.doubleOriginalSphereProjection z := rfl

end LowDimensionalTopology.Geometry.Surfaces
