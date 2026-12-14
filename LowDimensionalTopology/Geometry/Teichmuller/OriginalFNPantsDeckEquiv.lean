/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoveringModelTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsFreeGroup
public import Mathlib.Algebra.Group.Action.Faithful

/-!
# Exact pants deck groups under an actual marking lift

The actual whole-cover square induces one simultaneous group isomorphism
between the exact component stabilizers.  This retains multiplication,
inversion and every fixed peripheral word; it is stronger than choosing
an unrelated target deck element for each source element.  A source free
basis therefore transports as one coherent free basis through that SAME
lift.  No analyticity of the marking or of the cover lift is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic Mobius DiscreteGroups

private theorem exists_mulEquiv_of_actual_intertwiners
    {G H U V : Type*} [Group G] [Group H] [MulAction G U] [MulAction H V]
    [FaithfulSMul G U] [FaithfulSMul H V] (f : U ≃ V)
    (hforward : ∀ a : G, ∃ b : H, ∀ u, f (a • u) = b • f u)
    (hbackward : ∀ b : H, ∃ a : G, ∀ v, f.symm (b • v) = a • f.symm v) :
    ∃ ρ : G ≃* H, ∀ a u, f (a • u) = ρ a • f u := by
  choose ρ hρ using hforward
  have hmul (a b : G) : ρ (a * b) = ρ a * ρ b := by
    apply eq_of_smul_eq_smul (α := V)
    intro v
    obtain ⟨u, rfl⟩ := f.surjective v
    rw [← hρ, mul_smul, hρ, hρ, mul_smul]
  let R : G →* H :=
    { toFun := ρ
      map_one' := by
        apply eq_of_smul_eq_smul (α := V)
        intro v
        obtain ⟨u, rfl⟩ := f.surjective v
        rw [← hρ, one_smul, one_smul]
      map_mul' := hmul }
  have hinj : Function.Injective R := by
    intro a b hab
    apply eq_of_smul_eq_smul (α := U)
    intro u
    apply f.injective
    rw [hρ, hρ]
    exact congrArg (fun c : H => c • f u) hab
  have hsurj : Function.Surjective R := by
    intro b
    obtain ⟨a, ha⟩ := hbackward b
    refine ⟨a, ?_⟩
    apply eq_of_smul_eq_smul (α := V)
    intro v
    obtain ⟨u, rfl⟩ := f.surjective v
    change ρ a • f u = b • f u
    rw [← hρ]
    have h := congrArg f (ha (f u))
    simpa only [f.apply_symm_apply, f.symm_apply_apply] using h.symm
  exact ⟨MulEquiv.ofBijective R ⟨hinj, hsurj⟩, hρ⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (P : Set X) (Q : Set Y) (z : M.discCover ⁻¹' P) (w : N.discCover ⁻¹' Q)

local notation "KM" => pantsNielsenStabilizer M P z
local notation "KN" => pantsNielsenStabilizer N Q w
local notation "CM" => connectedComponentIn (M.discCover ⁻¹' P) z.val
local notation "CN" => connectedComponentIn (N.discCover ⁻¹' Q) w.val

local instance sourcePantsDiscAction : MulAction KM extendedUnitDisc :=
  mobiusDomainAction (pantsNielsenExtensionDomain M P z)
local instance targetPantsDiscAction : MulAction KN extendedUnitDisc :=
  mobiusDomainAction (pantsNielsenExtensionDomain N Q w)

private theorem pants_disc_action_faithful : FaithfulSMul KM extendedUnitDisc := by
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : MulAction M.group extendedUnitDisc := mobiusDomainAction D
  let : IsCancelSMul M.group extendedUnitDisc :=
    mobius_discontinuous_noElliptic_isCancelSMul M.group
      ((isMobiusDiscontinuousOn_iff_subtype M.group extendedUnitDisc M.invariant).mp M.discontinuous)
      M.no_elliptic
  refine ⟨?_⟩
  intro a b hab
  let a₀ : M.group := ⟨a.val, a.property.1⟩
  let b₀ : M.group := ⟨b.val, b.property.1⟩
  let u : extendedUnitDisc := discFiniteHomeomorph.symm 0
  have he : a₀ • u = b₀ • u := hab u
  have ha₀ : a₀ = b₀ := IsCancelSMul.right_cancel a₀ b₀ u he
  exact Subtype.ext (congrArg (fun d : M.group => d.val) ha₀)

/-- The same actual disc lift gives one full isomorphism of the exact
original pants stabilizers, intertwining every element simultaneously. -/
theorem exists_originalFNPantsDeckEquiv
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) :
    ∃ ρ : KM ≃* KN, ∀ a u, f (a • u) = ρ a • f u := by
  let : FaithfulSMul KM extendedUnitDisc := pants_disc_action_faithful M P z
  let : FaithfulSMul KN extendedUnitDisc := pants_disc_action_faithful N Q w
  have hfinv (v : extendedUnitDisc) : M.discCover (f.symm v) = E.symm (N.discCover v) := by
    apply E.injective
    rw [E.apply_symm_apply, ← hf, f.apply_symm_apply]
  have hinvC : f.symm '' CN = CM := by
    rw [← hfC, image_image]
    simpa only [Function.comp_def, f.symm_apply_apply] using image_id' CM
  exact exists_mulEquiv_of_actual_intertwiners f.toEquiv
    (M.exists_crossModel_pantsStabilizer_intertwiner N P Q z w E f hf hfC)
    (N.exists_crossModel_pantsStabilizer_intertwiner M Q P w z E.symm f.symm hfinv hinvC)

/-- One source free basis transports through the same actual marking
lift, retaining every free word rather than selecting its letters
independently on the target. -/
theorem exists_originalFNPantsTransportedFreeBasis
    (E : X ≃ₜ Y) (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hfC : f '' CM = CN) (b : FreeGroupBasis (Fin 2) KM) :
    ∃ (ρ : KM ≃* KN) (c : FreeGroupBasis (Fin 2) KN),
      c = b.map ρ ∧
      (∀ a u, f (a • u) = ρ a • f u) ∧
      ∀ (W : FreeGroup (Fin 2)) (u : extendedUnitDisc),
        f (b.repr.symm W • u) = c.repr.symm W • f u := by
  obtain ⟨ρ, hρ⟩ := exists_originalFNPantsDeckEquiv M N P Q z w E f hf hfC
  refine ⟨ρ, b.map ρ, rfl, hρ, ?_⟩
  intro W u
  exact hρ (b.repr.symm W) u

end LowDimensionalTopology.Geometry.Teichmuller
