/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNWholeDeckEquiv
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNUniversalDeckWords

/-! The anchored original marking produces one equivalence of the whole
geometric deck groups. Its action on every canonical free word is proved
simultaneously; no SL representative section is assumed multiplicative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius DiscreteGroups
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m n : MarkedRiemannSurface.{0, 0} R}

/-- Evaluation of all canonical words in the actual whole disc deck group. -/
def canonicalWordDiscDeck (P : NormalizedCanonicalFuchsianModel hg e m) :
    FreeGroup (StandardLabels g) →* P.model.group :=
  ((MulAut.conj cayleyMobius).toMonoidHom.comp
    (realSLMobius.comp
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))))).codRestrict _
      (fun w => P.model.cayley_conjugate_mem_group_of_deck _
        (canonicalWord_preserves_halfPlaneCover P w))

theorem canonicalWordDiscDeck_val (P : NormalizedCanonicalFuchsianModel hg e m)
    (w : FreeGroup (StandardLabels g)) :
    (canonicalWordDiscDeck P w).val = discCayleyMobius
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w) := rfl

/-- One anchored lift of the actual smooth marking change produces ONE
whole geometric deck equivalence, with exact compatibility with EVERY
canonical based word, including all peripheral pairs and joining words. -/
theorem NormalizedCanonicalFuchsianModel.exists_marking_whole_deck_equiv
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (Q : NormalizedCanonicalFuchsianModel hg e n) :
    let : MulAction P.model.group extendedUnitDisc :=
      mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
    let : MulAction Q.model.group extendedUnitDisc :=
      mobiusDomainAction (unitDiscMobiusInvariantDomain Q.model.group Q.model.invariant)
    ∃ (F : extendedUnitDisc ≃ₜ extendedUnitDisc) (ρ : P.model.group ≃* Q.model.group),
      (∀ u, Q.model.discCover (F u) =
        n.marking.toHomeomorph (m.marking.toHomeomorph.symm (P.model.discCover u))) ∧
      (∀ a u, F (a • u) = ρ a • F u) ∧
      ∀ w : FreeGroup (StandardLabels g), ρ (canonicalWordDiscDeck P w) =
        canonicalWordDiscDeck Q w := by
  let : MulAction P.model.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
  let : MulAction Q.model.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain Q.model.group Q.model.invariant)
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := n.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.t2Space
  let := n.surface.t2Space
  let := m.surface.connectedSpace
  let := n.surface.connectedSpace
  obtain ⟨ΓP, _hΓP, hpP⟩ := P.model.exists_halfPlaneCover_uniformization
  obtain ⟨ΓQ, _hΓQ, hpQ⟩ := Q.model.exists_halfPlaneCover_uniformization
  let f := m.marking.toHomeomorph.symm.trans n.marking.toHomeomorph
  have hab : Q.model.halfPlaneCover Q.liftBase = f (P.model.halfPlaneCover P.liftBase) := by
    rw [P.liftBase_proj, Q.liftBase_proj]
    exact (congrArg n.marking.toHomeomorph
      (m.marking.toHomeomorph.symm_apply_apply _)).symm
  obtain ⟨H, hH, hHab⟩ := LiZhongQC.exists_lift hpP hpQ f P.liftBase Q.liftBase hab
  have hgen (d : Edge g) (u : ℍ) : H (P.matrices d • u) = Q.matrices d • H u := by
    rw [P.represents, Q.represents]
    exact (m.markedPolygonEndpointDeck_intertwines_lift n P.model Q.model e
      P.liftBase Q.liftBase P.liftBase_proj Q.liftBase_proj H hH hHab d u).symm
  have hword (w : FreeGroup (StandardLabels g)) : ∀ u : ℍ,
      H ((FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w) • u) =
        (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) w) • H u := by
    induction w using FreeGroup.induction_on with
    | one => simp only [map_one, one_smul, implies_true]
    | of z => simpa only [FreeGroup.lift_apply_of] using hgen ((edgeLabelEquiv g).symm z)
    | inv_of z ih =>
      simpa only [map_inv] using original_SL_intertwiner_inv H _ _ ih
    | mul x y ihx ihy =>
      simpa only [map_mul] using original_SL_intertwiner_mul H _ _ _ _ ihx ihy
  let F := originalSLDiscCoordinate.symm.trans (H.trans originalSLDiscCoordinate)
  have hFC (u : ℍ) : F (originalSLDiscCoordinate u) = originalSLDiscCoordinate (H u) := by
    simp only [F, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  have hF (u : extendedUnitDisc) : Q.model.discCover (F u) = f (P.model.discCover u) := by
    obtain ⟨v, rfl⟩ := originalSLDiscCoordinate.surjective u
    rw [hFC]
    exact hH v
  obtain ⟨ρ, hρ⟩ :=
    HyperbolicSurfaceModel.exists_whole_deck_equiv_of_covering_homeomorph P.model Q.model f F hF
  refine ⟨F, ρ, hF, hρ, ?_⟩
  intro w
  let : IsCancelSMul Q.model.group extendedUnitDisc :=
    mobius_discontinuous_noElliptic_isCancelSMul Q.model.group
      ((isMobiusDiscontinuousOn_iff_subtype Q.model.group extendedUnitDisc Q.model.invariant).mp
        Q.model.discontinuous) Q.model.no_elliptic
  let u : ℍ := ⟨Complex.I, by simp⟩
  apply IsCancelSMul.right_cancel _ _ (F (originalSLDiscCoordinate u))
  rw [← hρ]
  have hact (v : ℍ) :
      canonicalWordDiscDeck P w • originalSLDiscCoordinate v =
        originalSLDiscCoordinate
          ((FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w) • v) := by
    apply Subtype.ext
    rw [← originalSLDiscHomeomorph_coordinate, originalSLDiscHomeomorph_coe]
    rfl
  rw [hact u, hFC]
  have htarget : canonicalWordDiscDeck Q w • originalSLDiscCoordinate (H u) =
      originalSLDiscCoordinate
        ((FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) w) • H u) := by
    apply Subtype.ext
    rw [← originalSLDiscHomeomorph_coordinate, originalSLDiscHomeomorph_coe]
    rfl
  rw [hFC, htarget, hword]

end LowDimensionalTopology.Geometry.Teichmuller
