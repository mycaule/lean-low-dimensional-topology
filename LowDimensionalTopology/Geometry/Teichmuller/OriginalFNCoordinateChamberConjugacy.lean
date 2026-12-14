/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNJoinedCopyChambers
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCanonicalMarkingDeckEquiv
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSimultaneousMarkedComparisons

/-! Actual original cuff occurrences and their fixed joining words supply
agreement on ALL intersecting closed pants lifts. No adjacency hypothesis
or chamber-compatibility structure is added to the coordinate theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius DiscreteGroups LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private def adjacencyDiscPeriodHom : Deck →* complexMobiusGroup :=
  (MulAut.conj cayleyMobius).toMonoidHom.comp realSLMobius

private theorem original_fn_actual_joined_comparisons_adjacent
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m n : MarkedRiemannSurface.{0, 0} R}
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization P.model inc)
    (ρ : P.model.group ≃* Q.model.group)
    (hρ : ∀ W : FreeGroup (StandardLabels g),
      ρ (canonicalWordDiscDeck P W) = canonicalWordDiscDeck Q W)
    (perm : Fin (3 * g - 3) → Fin 2 → Equiv.Perm (Fin 3))
    (pairWords : Fin (3 * g - 3) → Fin 2 → Fin 2 → FreeGroup (StandardLabels g))
    (joinWords : Fin (3 * g - 3) → Fin 2 → FreeGroup (StandardLabels g))
    (w : Fin (3 * g - 3) → FreeGroup (StandardLabels g))
    (reverse : Fin (3 * g - 3) → Fin 2 → Bool)
    (hP : ∀ j, realSLMobius (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (w j)) ≠ 1)
    (htP : ∀ j, 4 < (Matrix.trace
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (w j)).val) ^ 2)
    (data : ∀ j c, OriginalFNCoherentCopyWordData D j c (perm j c)
      (fun i => FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (pairWords j c i))
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (w j))
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (joinWords j c)) (reverse j c))
    (hperm : ∀ j c, perm j c 0 = (inc.copy (j, c)).2)
    (hcov : ∀ j, Covers P.model.halfPlaneCover
      (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (w j)) (D.cuff j).toLoop)
    (V : Fin (3 * g - 3) → Fin 2 → Deck)
    (b : ∀ a, FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed))
    (C : Fin (2 * g - 2) → complexMobiusGroup)
    (hpair : ∀ a i, C a * (b a i).val * (C a)⁻¹ =
      (ρ ⟨(b a i).val, (b a i).property.1⟩).val)
    (hocc : ∀ j c, C (inc.copy (j, c)).1 = discCayleyMobius (V j c))
    (hjoined : ∀ j,
      realSLMobius
        (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (joinWords j 0) * V j 0 *
          (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (joinWords j 0))⁻¹) =
      realSLMobius
        (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (joinWords j 1) * V j 1 *
          (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (joinWords j 1))⁻¹)) :
    let : MulAction P.model.group extendedUnitDisc :=
      mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
    ∀ (a d : Fin (2 * g - 2)) (γ δ : P.model.group),
      (closure ((fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a) ∩
        closure ((fun u : extendedUnitDisc => δ • u) '' D.discPantsLift d)).Nonempty →
      (ρ γ).val * C a * γ.val⁻¹ = (ρ δ).val * C d * δ.val⁻¹ := by
  classical
  dsimp only
  let : MulAction P.model.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
  let τ : P.model.group →* complexMobiusGroup := Q.model.group.subtype.comp ρ.toMonoidHom
  let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
  let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
  let k := fun j c => canonicalWordDiscDeck P (joinWords j c)
  let J := fun j c => evalQ (joinWords j c) * V j c * (evalP (joinWords j c))⁻¹
  have hk (j : Fin (3 * g - 3)) (c : Fin 2) :
      τ (k j c) * C (inc.copy (j, c)).1 * (k j c).val⁻¹ = discCayleyMobius (J j c) := by
    change (ρ (canonicalWordDiscDeck P (joinWords j c))).val * C (inc.copy (j, c)).1 *
      (canonicalWordDiscDeck P (joinWords j c)).val⁻¹ = _
    rw [hρ, hocc, canonicalWordDiscDeck_val, canonicalWordDiscDeck_val]
    change adjacencyDiscPeriodHom _ * adjacencyDiscPeriodHom _ *
      (adjacencyDiscPeriodHom _)⁻¹ = adjacencyDiscPeriodHom _
    simp only [J, evalP, evalQ, map_mul, map_inv]
  have hJ (j : Fin (3 * g - 3)) (c d : Fin 2) :
      discCayleyMobius (J j c) = discCayleyMobius (J j d) := by
    apply (discCayleyMobius_eq_iff _ _).mpr
    fin_cases c <;> fin_cases d
    · rfl
    · exact hjoined j
    · exact (hjoined j).symm
    · rfl
  have htransport (η : P.model.group) (j : Fin (3 * g - 3)) (c : Fin 2) :
      τ (η * k j c) * C (inc.copy (j, c)).1 * (η * k j c).val⁻¹ =
        τ η * discCayleyMobius (J j c) * η.val⁻¹ := by
    calc
      _ = τ η * (τ (k j c) * C (inc.copy (j, c)).1 * (k j c).val⁻¹) * η.val⁻¹ := by
        rw [map_mul, Subgroup.coe_mul, mul_inv_rev]
        group
      _ = _ := by rw [hk]
  obtain ⟨f, hf, _hequiv⟩ := D.exists_all_disc_chamber_comparisons b τ C hpair
  intro a d γ δ hmeet
  let U := D.translateDiscCutChamber γ (D.baseDiscCutChamber a)
  let Z := D.translateDiscCutChamber δ (D.baseDiscCutChamber d)
  have hU : (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a = U.val := rfl
  have hZ : (fun u : extendedUnitDisc => δ • u) '' D.discPantsLift d = Z.val := rfl
  change τ γ * C a * γ.val⁻¹ = τ δ * C d * δ.val⁻¹
  rw [← hf U a γ hU, ← hf Z d δ hZ]
  by_cases he : U = Z
  · exact congrArg f he
  obtain ⟨j, η, c, r, _hcr, hUc, hZr⟩ := D.intersecting_disc_chambers_are_joined_pants
    perm (fun j c i => evalP (pairWords j c i)) (fun j => evalP (w j))
    (fun j c => evalP (joinWords j c)) reverse data hperm
    (fun j c => canonicalWord_preserves_halfPlaneCover P (joinWords j c))
    (fun j => canonicalWord_preserves_halfPlaneCover P (w j)) hP htP hcov U Z he hmeet
  have hUc' : (fun z : extendedUnitDisc => (η * k j c) • z) ''
      D.discPantsLift (inc.copy (j, c)).1 = U.val := hUc.symm
  have hZr' : (fun z : extendedUnitDisc => (η * k j r) • z) ''
      D.discPantsLift (inc.copy (j, r)).1 = Z.val := hZr.symm
  rw [hf U (inc.copy (j, c)).1 (η * k j c) hUc',
    hf Z (inc.copy (j, r)).1 (η * k j r) hZr', htransport, htransport, hJ j c r]

/-- Equal full original FN coordinates construct actual comparisons on
ALL lifted pants, and prove equality whenever their actual closures meet.
The proof identifies the same cuff, both original occurrences and one common
deck translate internally. No adjacency certificate is a hypothesis. -/
theorem OriginalFNRealization.exists_all_adjacent_pants_comparisons_of_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (m n : MarkedRiemannSurface.{0, 0} R)
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩) :

    ∃ (ρ : P.model.group ≃* Q.model.group),
      (∀ W : FreeGroup (StandardLabels g),
        ρ (canonicalWordDiscDeck P W) = canonicalWordDiscDeck Q W) ∧
    ∃ (D : OriginalFNRealization P.model inc) (_tD : OriginalFNMarkedTransport D₀ m D)
      (b : ∀ a, FreeGroupBasis (Fin 2)
        (pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed))
      (C : Fin (2 * g - 2) → complexMobiusGroup),
      (∀ a i, C a * (b a i).val * (C a)⁻¹ =
        (ρ ⟨(b a i).val, (b a i).property.1⟩).val) ∧
      let : MulAction P.model.group extendedUnitDisc :=
        mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
      ∀ (a d : Fin (2 * g - 2)) (γ δ : P.model.group),
        (closure ((fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a) ∩
          closure ((fun u : extendedUnitDisc => δ • u) '' D.discPantsLift d)).Nonempty →
        (ρ γ).val * C a * γ.val⁻¹ = (ρ δ).val * C d * δ.val⁻¹ := by
  obtain ⟨ρ, hρ, D, _E, tD, _tE, perm, pairWords, joinWords, w, reverse,
    hP, htP, _hQ, _htQ, dataP, _dataQ, V, b, C, hperm, hcov, _hraw, hpair, hocc, hjoined⟩ :=
    D₀.exists_simultaneous_marked_pants_comparisons_of_coordinates
      R hg hgenus hA hAlt φ Θ hφ hΘ m n P Q hcoord
  refine ⟨ρ, hρ, D, tD, b, C, hpair, ?_⟩
  exact original_fn_actual_joined_comparisons_adjacent P Q D ρ hρ perm pairWords joinWords w reverse
    hP htP dataP hperm (fun j => (hcov j).1) V b C hpair hocc hjoined

/-- The original complete real FN coordinates produce ONE conjugacy
of the entire actual source deck group with its based marking action.
Actual adjacent pants agreement is proved from those coordinates and the
unchanged original cut, then the existing ALL-chamber theorem propagates it. -/
theorem OriginalFNRealization.exists_marking_deck_conjugacy_of_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (m n : MarkedRiemannSurface.{0, 0} R)
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩) :

    ∃ (ρ : P.model.group ≃* Q.model.group),
      (∀ W : FreeGroup (StandardLabels g),
        ρ (canonicalWordDiscDeck P W) = canonicalWordDiscDeck Q W) ∧
    ∃ A : complexMobiusGroup, ∀ γ : P.model.group, A * γ.val * A⁻¹ = (ρ γ).val := by
  obtain ⟨ρ, hρ, D, _tD, b, C, hpair, hadj⟩ :=
    D₀.exists_all_adjacent_pants_comparisons_of_coordinates
      R hg hgenus hA hAlt φ Θ hφ hΘ m n P Q hcoord
  let τ : P.model.group →* complexMobiusGroup := Q.model.group.subtype.comp ρ.toMonoidHom
  obtain ⟨A, _hA, hconj⟩ := D.exists_full_deck_conjugacy_of_adjacent_pants_comparisons
    hg b τ C hpair hadj
  exact ⟨ρ, hρ, A, hconj⟩

end LowDimensionalTopology.Geometry.Teichmuller
