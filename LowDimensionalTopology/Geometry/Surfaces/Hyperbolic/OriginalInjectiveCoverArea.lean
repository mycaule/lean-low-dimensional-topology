module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.QuotientMetric

/-!
# Actual area on an injective original covering region

An open connected region on which the specified original disc cover is
injective is an actual quotient area patch. Its projected area therefore
equals the prescribed disc density area of that same lifted region.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology MeasureTheory

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable {RY : RiemannSurface Y}

/-- The original cover preserves actual area on every connected open region
where that same covering map is injective. -/
theorem HyperbolicSurfaceModel.areaMeasure_discCover_image_of_injOn
    (M : HyperbolicSurfaceModel RY) (U : Set extendedUnitDisc)
    (hUo : IsOpen U) (hUc : IsConnected U) (hinj : Set.InjOn M.discCover U) :
    M.areaMeasure (M.discCover '' U) =
      discHyperbolicArea (discFiniteHomeomorph '' U) := by
  let Q := MobiusDomainQuotient (unitDiscMobiusInvariantDomain M.group M.invariant)
  let π : extendedUnitDisc → Q :=
    mobiusDomainProjection (unitDiscMobiusInvariantDomain M.group M.invariant)
  have hπ := mobiusDomainProjection_isOpenQuotientMap
    (unitDiscMobiusInvariantDomain M.group M.invariant)
  let f : U → Q := fun z => π z.val
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hinj x.property y.property (congrArg M.homeomorph.symm hxy)
  have hfe : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap
      (hπ.continuous.comp continuous_subtype_val) hfi
      (hπ.isOpenMap.comp hUo.isOpenEmbedding_subtypeVal.isOpenMap)
  let e : U ≃ₜ range f := hfe.isEmbedding.toHomeomorph
  let P : DiscQuotientAreaPatch M.invariant :=
    { carrier := range f
      isOpen := hfe.isOpen_range
      isConnected := by
        let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hUc
        exact isConnected_range hfe.continuous
      lift := fun x => discFiniteHomeomorph (e.symm x).val
      continuous_lift := discFiniteHomeomorph.continuous.comp
        (continuous_subtype_val.comp e.symm.continuous)
      projects := by
        intro x
        change π (discFiniteHomeomorph.symm (discFiniteHomeomorph (e.symm x).val)) = x.val
        rw [discFiniteHomeomorph.symm_apply_apply]
        exact congrArg Subtype.val (e.apply_symm_apply x) }
  have hproj : M.homeomorph '' (M.discCover '' U) = range f := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      exact (M.homeomorph.apply_symm_apply _).symm
    · rintro ⟨z, rfl⟩
      exact ⟨M.discCover z.val, ⟨z.val, z.property, rfl⟩,
        M.homeomorph.apply_symm_apply _⟩
  have hlift : P.lift '' (Subtype.val ⁻¹' (M.homeomorph '' (M.discCover '' U))) =
      discFiniteHomeomorph '' U := by
    rw [hproj]
    apply Set.Subset.antisymm
    · rintro z ⟨x, _hx, rfl⟩
      exact ⟨(e.symm x).val, (e.symm x).property, rfl⟩
    · rintro z ⟨w, hw, rfl⟩
      refine ⟨e ⟨w, hw⟩, (e ⟨w, hw⟩).property, ?_⟩
      change discFiniteHomeomorph (e.symm (e ⟨w, hw⟩)).val = discFiniteHomeomorph w
      rw [e.symm_apply_apply]
  have hopen : IsOpen (M.discCover '' U) :=
    M.discCover_covering.isLocalHomeomorph.isOpenMap U hUo
  rw [M.areaMeasure_apply_patch P _ hopen.measurableSet (by
    change M.homeomorph '' (M.discCover '' U) ⊆ range f
    exact hproj.subset), hlift]
  rfl

end LowDimensionalTopology.Geometry.Surfaces
