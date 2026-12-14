module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInjectiveCoverArea
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Topology.Connected.LocallyConnected

/-! Area transport through the same original disc coordinates. The actual
density measure is compared on measurable subsets of genuine injective
covering patches; no complete uniformization of an open subsurface is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

local instance : MeasurableSpace extendedUnitDisc := borel _
local instance : BorelSpace extendedUnitDisc := ⟨rfl⟩

/-- The original cover preserves the actual density area of every measurable
subset of a connected open region on which that same cover is injective. -/
theorem HyperbolicSurfaceModel.areaMeasure_discCover_image_subset_of_injOn
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)
    (U : Set extendedUnitDisc) (hUo : IsOpen U) (hUc : IsConnected U)
    (hinj : Set.InjOn M.discCover U) (s : Set extendedUnitDisc)
    (hs : MeasurableSet s) (hsU : s ⊆ U) :
    M.areaMeasure (M.discCover '' s) = discHyperbolicArea (discFiniteHomeomorph '' s) := by
  let Q := MobiusDomainQuotient (unitDiscMobiusInvariantDomain M.group M.invariant)
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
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
  have hproj : M.homeomorph '' (M.discCover '' s) = f '' (Subtype.val ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hsU hz⟩, hz, (M.homeomorph.apply_symm_apply _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨M.discCover z.val, ⟨z.val, hz, rfl⟩, M.homeomorph.apply_symm_apply _⟩
  have hsub : M.homeomorph '' (M.discCover '' s) ⊆ P.carrier := by
    rw [hproj]
    exact image_subset_range _ _
  have hlift : P.lift '' (Subtype.val ⁻¹' (M.homeomorph '' (M.discCover '' s))) =
      discFiniteHomeomorph '' s := by
    rw [hproj]
    apply Set.Subset.antisymm
    · rintro y ⟨a, ⟨u, hu, hua⟩, rfl⟩
      have hea : e u = a := Subtype.ext hua
      exact ⟨u.val, hu, congrArg (fun v : U => discFiniteHomeomorph v.val)
        (by rw [← hea, e.symm_apply_apply]) |>.symm⟩
    · rintro y ⟨u, hu, rfl⟩
      refine ⟨e ⟨u, hsU hu⟩, ⟨⟨u, hsU hu⟩, hu, rfl⟩, ?_⟩
      change discFiniteHomeomorph (e.symm (e ⟨u, hsU hu⟩)).val = discFiniteHomeomorph u
      rw [e.symm_apply_apply]
  have hsimage : MeasurableSet (M.discCover '' s) := by
    have heq : M.discCover '' s = M.homeomorph.symm '' (f '' (Subtype.val ⁻¹' s)) := by
      rw [← hproj, image_image]
      simp only [M.homeomorph.symm_apply_apply, image_id']
    rw [heq]
    exact M.homeomorph.symm.measurableEmbedding.measurableSet_image.mpr
      (hfe.measurableEmbedding.measurableSet_image.mpr (hs.preimage measurable_subtype_coe))
  rw [M.areaMeasure_apply_patch P _ hsimage hsub, hlift]
  rfl

/-- An actual open embedding which commutes with two original disc covers
on an open lifted region preserves the original restricted area measure.
The lifted region really projects onto the entire given original subsurface. -/
theorem HyperbolicSurfaceModel.areaMeasure_comap_eq_of_discCover
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (V : Set X) (hVo : IsOpen V) (f : V → Y) (hfe : IsOpenEmbedding f)
    (U : Set extendedUnitDisc) (hUo : IsOpen U)
    (hUV : ∀ u ∈ U, M.discCover u ∈ V) (hsurj : V ⊆ M.discCover '' U)
    (hsquare : ∀ u : U, f ⟨M.discCover u.val, hUV u.val u.property⟩ = N.discCover u.val) :
    M.areaMeasure.comap (Subtype.val : V → X) = N.areaMeasure.comap f := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  let : SecondCountableTopology (MobiusDomainQuotient
      (unitDiscMobiusInvariantDomain M.group M.invariant)) := discQuotient_secondCountable M.invariant
  let : SecondCountableTopology X := M.homeomorph.secondCountableTopology
  have he := hVo.isOpenEmbedding_subtypeVal.measurableEmbedding
  have heq : (M.areaMeasure.comap (Subtype.val : V → X)).restrict univ =
      (N.areaMeasure.comap f).restrict univ := by
    apply Auxiliary.Measure.measure_restrict_eq_of_locally_eq
    intro x _hx
    obtain ⟨w, hwU, hwx⟩ := hsurj x.property
    obtain ⟨e₁, hw₁, he₁⟩ := M.discCover_covering.isLocalHomeomorph w
    obtain ⟨e₂, hw₂, he₂⟩ := N.discCover_covering.isLocalHomeomorph w
    let W := connectedComponentIn ((U ∩ e₁.source) ∩ e₂.source) w
    have hWo : IsOpen W := ((hUo.inter e₁.open_source).inter e₂.open_source).connectedComponentIn
    have hwW : w ∈ W := mem_connectedComponentIn ⟨⟨hwU, hw₁⟩, hw₂⟩
    have hWc : IsConnected W := ⟨⟨w, hwW⟩, isPreconnected_connectedComponentIn⟩
    have hWsub : W ⊆ (U ∩ e₁.source) ∩ e₂.source := connectedComponentIn_subset _ _
    have hW₁ : InjOn M.discCover W := by
      intro a ha b hb hab
      rw [he₁] at hab
      exact e₁.injOn (hWsub ha).1.2 (hWsub hb).1.2 hab
    have hW₂ : InjOn N.discCover W := by
      intro a ha b hb hab
      rw [he₂] at hab
      exact e₂.injOn (hWsub ha).2 (hWsub hb).2 hab
    let T : Set V := Subtype.val ⁻¹' (M.discCover '' W)
    have hTo : IsOpen T := (M.discCover_covering.isLocalHomeomorph.isOpenMap W hWo).preimage
      continuous_subtype_val
    refine ⟨T, hTo, ⟨w, hwW, hwx⟩, subset_univ _, ?_⟩
    apply Measure.ext
    intro s hs
    let A : Set extendedUnitDisc := W ∩ M.discCover ⁻¹' ((Subtype.val : V → X) '' s)
    have hAm : MeasurableSet A := hWo.measurableSet.inter
      (M.discCover_covering.continuous.measurable (he.measurableSet_image.mpr hs))
    have hA₁ : (Subtype.val : V → X) '' (s ∩ T) = M.discCover '' A := by
      ext y
      constructor
      · rintro ⟨a, ⟨has, hat⟩, rfl⟩
        obtain ⟨v, hv, hva⟩ := hat
        exact ⟨v, ⟨hv, ⟨a, has, hva.symm⟩⟩, hva⟩
      · rintro ⟨v, ⟨hv, ⟨a, has, hav⟩⟩, rfl⟩
        exact ⟨a, ⟨has, ⟨v, hv, hav.symm⟩⟩, hav⟩
    have hA₂ : f '' (s ∩ T) = N.discCover '' A := by
      ext y
      constructor
      · rintro ⟨a, ⟨has, hat⟩, rfl⟩
        obtain ⟨v, hv, hva⟩ := hat
        refine ⟨v, ⟨hv, ⟨a, has, hva.symm⟩⟩, ?_⟩
        exact (hsquare ⟨v, (hWsub hv).1.1⟩).symm.trans (congrArg f (Subtype.ext hva))
      · rintro ⟨v, ⟨hv, ⟨a, has, hav⟩⟩, rfl⟩
        refine ⟨a, ⟨has, ⟨v, hv, hav.symm⟩⟩, ?_⟩
        exact (congrArg f (Subtype.ext hav)).trans (hsquare ⟨v, (hWsub hv).1.1⟩)
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.comap_apply _ he.injective (fun _ => he.measurableSet_image.mpr) _ (hs.inter hTo.measurableSet),
      Measure.comap_apply _ hfe.injective (fun _ => hfe.measurableEmbedding.measurableSet_image.mpr)
        _ (hs.inter hTo.measurableSet), hA₁, hA₂,
      M.areaMeasure_discCover_image_subset_of_injOn W hWo hWc hW₁ A hAm inter_subset_left,
      N.areaMeasure_discCover_image_subset_of_injOn W hWo hWc hW₂ A hAm inter_subset_left]
  simpa only [Measure.restrict_univ] using heq

end LowDimensionalTopology.Geometry.Surfaces
