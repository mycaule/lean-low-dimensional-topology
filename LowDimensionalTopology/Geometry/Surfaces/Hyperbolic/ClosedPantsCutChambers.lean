/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsTwoNativeSides
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomotopicComponent

/-!
# Actual disc chambers and the exact original deck action

These helpers retain the genuine original disc covering, selected complement
components and exact component stabilizers. The two native adjacent chambers
transport to the unchanged disc. The free actual original deck action will
identify their corresponding points of the disjoint union of completed cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius DiscreteGroups DiscreteGroups.Action

/-- All actual components of the complement of a cut whose closures contain
a specified point, in the given original topology. -/
def cutAdjacentComponents {Y : Type*} [TopologicalSpace Y] (K : Set Y) (u : Y) : Set (Set Y) :=
  {C | ∃ v ∈ Kᶜ, connectedComponentIn Kᶜ v = C ∧ u ∈ closure C}

/-- A genuine homeomorphism sends each entire incident cut chamber to an
entire incident chamber of the image cut. -/
theorem cutAdjacentComponents_image_mem
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (K : Set Y) (u : Y) {C : Set Y} (hC : C ∈ cutAdjacentComponents K u) :
    e '' C ∈ cutAdjacentComponents (e '' K) (e u) := by
  obtain ⟨v, hv, hvC, huC⟩ := hC
  have hev : e v ∈ (e '' K)ᶜ := by
    rwa [mem_compl_iff, e.injective.mem_set_image]
  refine ⟨e v, hev, ?_, ?_⟩
  · have hecompl : e '' Kᶜ = (e '' K)ᶜ := e.toEquiv.image_compl K
    rw [← hecompl, ← e.image_connectedComponentIn hv, hvC]
  · rw [← e.image_closure]
    exact mem_image_of_mem e huC

/-- The whole actual incident-chamber family is preserved by homeomorphism. -/
theorem cutAdjacentComponents_image
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (K : Set Y) (u : Y) :
    (fun C : Set Y => e '' C) '' cutAdjacentComponents K u =
      cutAdjacentComponents (e '' K) (e u) := by
  apply subset_antisymm
  · rintro D ⟨C, hC, rfl⟩
    exact cutAdjacentComponents_image_mem e K u hC
  · intro D hD
    have hpre := cutAdjacentComponents_image_mem e.symm (e '' K) (e u) hD
    have hK : e.symm '' (e '' K) = K := e.symm_image_image K
    rw [hK, e.symm_apply_apply] at hpre
    exact ⟨e.symm '' D, hpre, e.image_symm_image D⟩

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

local instance cutChambersDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance cutChambersDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The original disc action is free, as derived from original
discontinuity and absence of elliptic transformations. -/
theorem HyperbolicSurfaceModel.discAction_isCancelSMul : IsCancelSMul M.group extendedUnitDisc :=
  mobius_discontinuous_noElliptic_isCancelSMul M.group
    ((isMobiusDiscontinuousOn_iff_subtype M.group extendedUnitDisc M.invariant).mp M.discontinuous)
    M.no_elliptic

/-- The original disc covering is invariant under every actual deck element. -/
theorem HyperbolicSurfaceModel.discCover_smul (g : M.group) (u : extendedUnitDisc) :
    M.discCover (g • u) = M.discCover u :=
  congrArg M.homeomorph.symm
    (mobiusDomainProjection_smul (unitDiscMobiusInvariantDomain M.group M.invariant) g u)

/-- The fibres of the actual original covering are exactly its actual deck
orbits, with the direction of the translating element retained. -/
theorem HyperbolicSurfaceModel.discCover_eq_iff_exists_smul (u v : extendedUnitDisc) :
    M.discCover u = M.discCover v ↔ ∃ g : M.group, g • u = v := by
  constructor
  · intro huv
    exact MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact (M.homeomorph.symm.injective huv.symm)))
  · rintro ⟨g, rfl⟩
    exact (M.discCover_smul g u).symm

/-- The actual original disc deck action preserves the full cut preimage
and its complement as entire sets. -/
theorem HyperbolicSurfaceModel.discCut_image_compl
    (L : Set (Set X)) (g : M.group) :
    (fun u : extendedUnitDisc => g • u) '' (M.discCover ⁻¹' ⋃₀ L)ᶜ =
      (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
  apply subset_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    change M.discCover (g • u) ∉ ⋃₀ L
    rwa [M.discCover_smul]
  · intro u hu
    refine ⟨g⁻¹ • u, ?_, smul_inv_smul g u⟩
    change M.discCover (g⁻¹ • u) ∉ ⋃₀ L
    rwa [M.discCover_smul]

/-- A chosen lift of an actual original complement component is an entire
component of the complement of the whole actual lifted cut. -/
theorem HyperbolicSurfaceModel.geodesicComplement_chosenLift_eq_full_component
    (L : Set (Set X)) (P : Set X) (hP : P ∈ geodesicComplementComponents L)
    (s : M.discCover ⁻¹' P) :
    connectedComponentIn (M.discCover ⁻¹' P) s.val =
      connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ s.val := by
  obtain ⟨x, _hx, hPx⟩ := hP
  have hs : M.discCover s.val ∈ connectedComponentIn (⋃₀ L)ᶜ x := hPx.symm ▸ s.property
  have h := connectedComponentIn_preimage_connectedComponentIn M.discCover
    M.discCover_covering.continuous (⋃₀ L)ᶜ x s.val hs
  rwa [hPx, preimage_compl] at h

/-- A seed in each actual original complement component is produced from
its nonemptiness and the original covering's surjectivity. -/
def geodesicComplementComponentSeed (L : Set (Set X))
    (P : {P : Set X // P ∈ geodesicComplementComponents L}) : M.discCover ⁻¹' P.val := by
  classical
  have hex : Nonempty (M.discCover ⁻¹' P.val) := by
    obtain ⟨x, hx⟩ := (isConnected_of_mem_geodesicComplementComponents L P.property).nonempty
    obtain ⟨u, hu⟩ := M.discCover_surjective x
    exact ⟨u, by change M.discCover u ∈ P.val; rw [hu]; exact hx⟩
  exact Classical.choice hex

/-- At an actual original cuff lift point, the whole incident-chamber
family in the unchanged original disc has cardinality exactly two. -/
theorem HyperbolicSurfaceModel.geodesicCut_disc_adjacent_components_ncard
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (u : extendedUnitDisc) (hu : M.discCover u ∈ ⋃₀ L) :
    (cutAdjacentComponents (M.discCover ⁻¹' ⋃₀ L) u).ncard = 2 := by
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hcut : E '' (M.halfPlaneCover ⁻¹' ⋃₀ L) = M.discCover ⁻¹' ⋃₀ L := by
    change E '' (E ⁻¹' (M.discCover ⁻¹' ⋃₀ L)) = M.discCover ⁻¹' ⋃₀ L
    exact E.image_preimage _
  have him := cutAdjacentComponents_image E (M.halfPlaneCover ⁻¹' ⋃₀ L) (E.symm u)
  rw [hcut, E.apply_symm_apply] at him
  rw [← him, Set.ncard_image_of_injective _ E.injective.image_injective]
  apply M.geodesicCut_native_adjacent_components_ncard L hL hdis hgeo (E.symm u)
  change M.discCover (E (E.symm u)) ∈ ⋃₀ L
  rwa [E.apply_symm_apply]

end LowDimensionalTopology.Geometry.Surfaces
