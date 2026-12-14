/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalModelRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedCanonicalChordLifts
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordLiftSimplicity
import all LowDimensionalTopology.Geometry.Teichmuller.CanonicalChordLiftSimplicity

/-! The actual prescribed midpoint chords lift in a signed model before
any choice of the alpha endpoint's sign. All generators and opposite
endpoint-monodromy words are retained literally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The exact original normalized model represents both chord endpoint decks
at the endpoint of one shared lifted radial path, using its given final matrices. -/
theorem last_chord_monodromy (P : SignedCanonicalFuchsianModel hg e m) :
    let eP := m.marking.toHomeomorph.symm.trans e
    let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
      P.model.halfPlaneCover_surjective
    let r := (HandleChord.sharedRadialPath (finalHandle hg)).map eP.symm.continuous
    let zc := P.model.halfPlaneCover_covering.monodromy
      (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
    ∀ z : ℍ,
      (q.fundamentalGroupEquiv zc
          (pathClass ((HandleChord.aChord (finalHandle hg)).map eP.symm.continuous))).unop • z =
        (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z ∧
      (q.fundamentalGroupEquiv zc
          (pathClass ((HandleChord.bChord (finalHandle hg)).map eP.symm.continuous))).unop • z =
        (P.matrices (finalHandle hg, (1 : Fin 2)) *
          P.matrices (finalHandle hg, (0 : Fin 2)) *
          (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • z := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let Db := P.model.markedPolygonEndpointDeck eP P.liftBase P.liftBase_proj
    (finalHandle hg, (1 : Fin 2))
  have h := P.model.markedPolygon_chord_monodromy eP P.liftBase P.liftBase_proj (finalHandle hg)
  have hinv (z : ℍ) : (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z = Db⁻¹ • z := by
    apply (MulAction.toPerm (P.matrices (finalHandle hg, (1 : Fin 2)))).injective
    change P.matrices (finalHandle hg, (1 : Fin 2)) •
        ((P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • z) =
      P.matrices (finalHandle hg, (1 : Fin 2)) • (Db⁻¹ • z)
    rw [smul_inv_smul, P.represents]
    exact (smul_inv_smul Db z).symm
  dsimp only
  intro z
  constructor
  · rw [h.1]
    exact (hinv z).symm
  · rw [h.2]
    simp only [mul_smul, P.represents, hinv]
    rfl

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel


namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The two prescribed midpoint chords have continuous equivariant lifts through
the same actual endpoint of the lifted radial basepath. -/
theorem exists_last_chord_lifts (P : SignedCanonicalFuchsianModel hg e m) :
    let eP := m.marking.toHomeomorph.symm.trans e
    let r := (sharedRadialPath (finalHandle hg)).map eP.symm.continuous
    let zc := P.model.halfPlaneCover_covering.monodromy
      (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
    ∃ a b : C(ℝ, ℍ), a 0 = zc ∧ b 0 = zc ∧
      (∀ t, P.model.halfPlaneCover (a t) =
        eP.symm (periodicLoop (aChord (finalHandle hg)) t)) ∧
      (∀ t, P.model.halfPlaneCover (b t) =
        eP.symm (periodicLoop (bChord (finalHandle hg)) t)) ∧
      (∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t) ∧
      ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
        P.matrices (finalHandle hg, (0 : Fin 2)) *
        (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
    P.model.halfPlaneCover_surjective
  let r := (sharedRadialPath (finalHandle hg)).map eP.symm.continuous
  let zc := P.model.halfPlaneCover_covering.monodromy
    (Path.Homotopic.Quotient.mk r.symm) ⟨P.liftBase, P.liftBase_proj⟩
  obtain ⟨a, ha0, hpa, ha⟩ := exists_periodic_lift q
    ((aChord (finalHandle hg)).map eP.symm.continuous) zc
  obtain ⟨b, hb0, hpb, hb⟩ := exists_periodic_lift q
    ((bChord (finalHandle hg)).map eP.symm.continuous) zc
  refine ⟨a, b, ha0, hb0, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (hpa t).trans (periodicLoop_map _ _ t)
  · intro t
    exact (hpb t).trans (periodicLoop_map _ _ t)
  · intro t
    rw [ha t]
    exact (P.last_chord_monodromy (a t)).1
  · intro t
    rw [hb t]
    exact (P.last_chord_monodromy (b t)).2

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel


namespace LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
open Surfaces Surfaces.HandlePresentation Surfaces.HandleChord CanonicalAxisSeparation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
variable {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g} {m : MarkedRiemannSurface.{0, 0} R}

/-- The original prescribed chord lifts are injective and have exactly one
meeting, at their common lift of the polygon center. -/
theorem last_chord_lifts_injective_meet (P : SignedCanonicalFuchsianModel hg e m)
    (a b : C(ℝ, ℍ)) (h0 : a 0 = b 0)
    (hpa : ∀ t, P.model.halfPlaneCover (a t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (aChord (finalHandle hg)) t))
    (hpb : ∀ t, P.model.halfPlaneCover (b t) =
      (m.marking.toHomeomorph.symm.trans e).symm
        (periodicLoop (bChord (finalHandle hg)) t))
    (ha : ∀ t, a (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹ • a t)
    (hb : ∀ t, b (t + 1) = (P.matrices (finalHandle hg, (1 : Fin 2)) *
      P.matrices (finalHandle hg, (0 : Fin 2)) *
      (P.matrices (finalHandle hg, (1 : Fin 2)))⁻¹) • b t) :
    Function.Injective a ∧ Function.Injective b ∧ ∀ s t, a s = b t → s = 0 ∧ t = 0 := by
  let eP := m.marking.toHomeomorph.symm.trans e
  let i := finalHandle hg
  let A : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inl i)
  let B : LiZhongQC.surfaceGroup g := PresentedGroup.of (Sum.inr i)
  obtain ⟨ρ, hρ⟩ := P.exists_deckMarking
  let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
    P.model.halfPlaneCover_surjective
  let : IsCancelSMul (deck P.model.halfPlaneCover) ℍ := q.isCancelSMul
  let da := ρ (B⁻¹)
  let db := ρ (B * A * B⁻¹)
  have hpowers : ∀ k l : ℤ, da ^ k = db ^ l → k = 0 ∧ l = 0 := by
    intro k l hkl
    apply chord_deck_powers_independent i k l
    apply ρ.injective
    change ρ ((B⁻¹) ^ k) = ρ ((B * A * B⁻¹) ^ l)
    calc
      ρ ((B⁻¹) ^ k) = da ^ k := map_zpow ρ _ _
      _ = db ^ l := hkl
      _ = ρ ((B * A * B⁻¹) ^ l) := (map_zpow ρ _ _).symm
  have hA (z : ℍ) : P.matrices (i, (0 : Fin 2)) • z = ρ A • z := by
    simpa only [edgeLabelEquiv_a, A] using hρ (i, (0 : Fin 2)) z
  have hB (z : ℍ) : P.matrices (i, (1 : Fin 2)) • z = ρ B • z := by
    simpa only [edgeLabelEquiv_b, B] using hρ (i, (1 : Fin 2)) z
  have hBi (z : ℍ) : (P.matrices (i, (1 : Fin 2)))⁻¹ • z = ρ (B⁻¹) • z := by
    apply (MulAction.toPerm (P.matrices (i, (1 : Fin 2)))).injective
    change P.matrices (i, (1 : Fin 2)) • ((P.matrices (i, (1 : Fin 2)))⁻¹ • z) =
      P.matrices (i, (1 : Fin 2)) • (ρ (B⁻¹) • z)
    rw [smul_inv_smul, hB, map_inv]
    exact (smul_inv_smul (ρ B) z).symm
  have hda : ∀ t, a (t + 1) = da • a t := fun t => (ha t).trans (hBi (a t))
  have hdb : ∀ t, b (t + 1) = db • b t := by
    intro t
    rw [hb, mul_smul, mul_smul, hBi, hA, hB]
    simp only [db, map_mul, mul_smul]
  have hpa' : ∀ t, (eP ∘ P.model.halfPlaneCover) (a t) = periodicLoop (aChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (a t)) = _
    rw [hpa]
    exact eP.apply_symm_apply _
  have hpb' : ∀ t, (eP ∘ P.model.halfPlaneCover) (b t) = periodicLoop (bChord i) t := by
    intro t
    change eP (P.model.halfPlaneCover (b t)) = _
    rw [hpb]
    exact eP.apply_symm_apply _
  refine ⟨equivariant_lift_injective _ _ _ da hpa' hda (aChord_periodic_simple i)
      (fun n hn => (hpowers n 0 (by simpa using hn)).1),
    equivariant_lift_injective _ _ _ db hpb' hdb (bChord_periodic_simple i)
      (fun n hn => (hpowers 0 n (by simpa using hn.symm)).2), ?_⟩
  intro s t hst
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := aChord_bChord_meet_integer i s t
    ((hpa' s).symm.trans ((congrArg (eP ∘ P.model.halfPlaneCover) hst).trans (hpb' t)))
  have hdeck : da ^ k = db ^ l := by
    apply IsCancelSMul.right_cancel _ _ (a 0)
    rw [equivariant_line_zpow da a hda, h0, equivariant_line_zpow db b hdb,
      zero_add, zero_add, ← hk, ← hl]
    exact hst
  obtain ⟨hk0, hl0⟩ := hpowers k l hdeck
  constructor
  · simpa only [hk0, Int.cast_zero] using hk
  · simpa only [hl0, Int.cast_zero] using hl

end LowDimensionalTopology.Geometry.Teichmuller.SignedCanonicalFuchsianModel
