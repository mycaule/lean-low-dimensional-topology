/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsDeckEquiv
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConnectedPantsExtension

/-! The actual whole-cover marking lift produces ONE isomorphism of the
entire geometric deck groups, simultaneously on every source deck element.
No chosen SL representative or fixed-word section is assumed multiplicative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups

/-- The SAME actual whole-disc lift intertwines the ENTIRE genuine deck
group through one produced multiplicative equivalence. -/
theorem HyperbolicSurfaceModel.exists_whole_deck_equiv_of_covering_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (E : X ≃ₜ Y) (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ u, N.discCover (F u) = E (M.discCover u)) :
    let : MulAction M.group extendedUnitDisc :=
      mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
    let : MulAction N.group extendedUnitDisc :=
      mobiusDomainAction (unitDiscMobiusInvariantDomain N.group N.invariant)
    ∃ ρ : M.group ≃* N.group, ∀ a u, F (a • u) = ρ a • F u := by
  let : MulAction M.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
  let : MulAction N.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain N.group N.invariant)
  let : ConnectedSpace extendedUnitDisc := discRiemannSurface.connectedSpace
  let z : M.discCover ⁻¹' (univ : Set X) := ⟨discFiniteHomeomorph.symm 0, mem_univ _⟩
  let w : N.discCover ⁻¹' (univ : Set Y) := ⟨F z.val, mem_univ _⟩
  have hpreM : IsPreconnected (M.discCover ⁻¹' (univ : Set X)) := by
    simpa only [preimage_univ] using (isPreconnected_univ : IsPreconnected (univ : Set extendedUnitDisc))
  have hpreN : IsPreconnected (N.discCover ⁻¹' (univ : Set Y)) := by
    simpa only [preimage_univ] using (isPreconnected_univ : IsPreconnected (univ : Set extendedUnitDisc))
  have hKM := pantsNielsenStabilizer_eq_of_preconnected_preimage M univ z hpreM
  have hKN := pantsNielsenStabilizer_eq_of_preconnected_preimage N univ w hpreN
  have hcomp : F '' connectedComponentIn (M.discCover ⁻¹' (univ : Set X)) z.val =
      connectedComponentIn (N.discCover ⁻¹' (univ : Set Y)) w.val := by
    simp only [preimage_univ, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.image_univ_of_surjective F.surjective
  obtain ⟨ρ, hρ⟩ := exists_originalFNPantsDeckEquiv M N univ univ z w E F hF hcomp
  let CM : pantsNielsenStabilizer M univ z ≃* M.group := MulEquiv.subgroupCongr hKM
  let CN : pantsNielsenStabilizer N univ w ≃* N.group := MulEquiv.subgroupCongr hKN
  let A : M.group ≃* N.group := CM.symm.trans (ρ.trans CN)
  refine ⟨A, ?_⟩
  intro a u
  exact hρ (CM.symm a) u

end LowDimensionalTopology.Geometry.Teichmuller
