/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSimultaneousPeripheralData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCanonicalMarkingDeckEquiv
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGlobalChamberConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedWordComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoherentComparisonConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualWordComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport

/-! Simultaneous fixed based words compare the actual stabilizer bases
through one complete marking homomorphism. The original joining words and
all occurrence comparisons remain visible for the adjacency argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Pointwise
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC DiscreteGroups
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private def discPeriodHom : Deck →* complexMobiusGroup :=
  (MulAut.conj cayleyMobius).toMonoidHom.comp realSLMobius

/-- Undo the same source and target joining elements, retaining the same
reference direction of the main cuff. Both original generators follow. -/
theorem peripheral_pair_conjugacy_of_joined_words
    {G : Type*} [Group G] (a b a' b' s s' k k' v : G) (reverse : Bool)
    (hsource : k * a * k⁻¹ = if reverse then s⁻¹ else s)
    (htarget : k' * a' * k'⁻¹ = if reverse then s'⁻¹ else s')
    (hmain : (k' * v * k⁻¹) * s * (k' * v * k⁻¹)⁻¹ = s')
    (hneighbor : (k' * v * k⁻¹) * (k * b * k⁻¹) * (k' * v * k⁻¹)⁻¹ =
      k' * b' * k'⁻¹) :
    v * a * v⁻¹ = a' ∧ v * b * v⁻¹ = b' := by
  have hmain' : (k' * v * k⁻¹) * (k * a * k⁻¹) * (k' * v * k⁻¹)⁻¹ =
      k' * a' * k'⁻¹ := by
    rw [hsource, htarget]
    cases reverse
    · exact hmain
    · simpa only [↓reduceIte, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hmain
  have cancel (x y : G)
      (h : (k' * v * k⁻¹) * (k * x * k⁻¹) * (k' * v * k⁻¹)⁻¹ =
        k' * y * k'⁻¹) : v * x * v⁻¹ = y := by
    calc
      _ = k'⁻¹ * ((k' * v * k⁻¹) * (k * x * k⁻¹) * (k' * v * k⁻¹)⁻¹) * k' := by group
      _ = k'⁻¹ * (k' * y * k'⁻¹) * k' := by rw [h]
      _ = _ := by group
  exact ⟨cancel a a' hmain', cancel b b' hneighbor⟩

section Basis
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {D : OriginalFNRealization M inc} {j : Fin (3 * g - 3)} {c : Fin 2}
    {perm : Equiv.Perm (Fin 3)} {B : Fin 2 → Deck} {A K : Deck} {reverse : Bool}

/-- The coherent word basis is a basis of the literal actual source
chamber stabilizer, with its geometric transformations unchanged. -/
def OriginalFNCoherentCopyWordData.actualBasis
    (data : OriginalFNCoherentCopyWordData D j c perm B A K reverse) :
    FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer M (D.component (inc.copy (j, c)).1).val
        (D.pants (inc.copy (j, c)).1).seed) :=
  data.basis.map (MulEquiv.subgroupCongr (by rw [data.model_eq]; rfl))

theorem OriginalFNCoherentCopyWordData.actualBasis_val
    (data : OriginalFNCoherentCopyWordData D j c perm B A K reverse) (i : Fin 2) :
    discCayleyMobius (B i) = (data.actualBasis i).val := data.basis_eq i
end Basis

/-- Exact comparisons of the original fixed pair words yield the actual
indexed stabilizer bases and their comparison with ONE whole marking
homomorphism. Comparisons chosen at different occurrences of the same
pants are proved equal by their actual noncommuting free basis. -/
theorem exists_actual_pants_comparisons_of_fixed_pair_words
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m n : MarkedRiemannSurface.{0, 0} R}
    (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization P.model inc)
    (ρ : P.model.group ≃* Q.model.group)
    (hρ : ∀ w : FreeGroup (StandardLabels g),
      ρ (canonicalWordDiscDeck P w) = canonicalWordDiscDeck Q w)
    (perm : Fin (3 * g - 3) → Fin 2 → Equiv.Perm (Fin 3))
    (pairWords : Fin (3 * g - 3) → Fin 2 → Fin 2 → FreeGroup (StandardLabels g))
    (A : Fin (3 * g - 3) → Deck) (K : Fin (3 * g - 3) → Fin 2 → Deck)
    (reverse : Fin (3 * g - 3) → Fin 2 → Bool)
    (data : ∀ j c, OriginalFNCoherentCopyWordData D j c (perm j c)
      (fun i => FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
        (pairWords j c i)) (A j) (K j c) (reverse j c))
    (V : Fin (3 * g - 3) → Fin 2 → Deck)
    (hV : ∀ j c i, realSLMobius (V j c *
      FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (pairWords j c i) *
        (V j c)⁻¹) = realSLMobius
          (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (pairWords j c i))) :
    ∃ (b : ∀ a, FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed))
      (C : Fin (2 * g - 2) → complexMobiusGroup),
      (∀ a i, C a * (b a i).val * (C a)⁻¹ =
        (ρ ⟨(b a i).val, (b a i).property.1⟩).val) ∧
      ∀ j c, C (inc.copy (j, c)).1 = discCayleyMobius (V j c) := by
  classical
  let : MulAction P.model.group extendedUnitDisc :=
    mobiusDomainAction (unitDiscMobiusInvariantDomain P.model.group P.model.invariant)
  let τ : P.model.group →* complexMobiusGroup := Q.model.group.subtype.comp ρ.toMonoidHom
  let bocc := fun j c => (data j c).actualBasis
  have hocc (j : Fin (3 * g - 3)) (c i : Fin 2) :
      discCayleyMobius (V j c) * (bocc j c i).val * (discCayleyMobius (V j c))⁻¹ =
        τ ⟨(bocc j c i).val, (bocc j c i).property.1⟩ := by
    have hword : (⟨(bocc j c i).val, (bocc j c i).property.1⟩ : P.model.group) =
        canonicalWordDiscDeck P (pairWords j c i) := by
      apply Subtype.ext
      exact ((data j c).actualBasis_val i).symm
    change _ = (ρ _).val
    rw [hword, hρ]
    rw [← (data j c).actualBasis_val i, canonicalWordDiscDeck_val]
    change discPeriodHom (V j c) * discPeriodHom _ * (discPeriodHom (V j c))⁻¹ = discPeriodHom _
    have hh := (discCayleyMobius_eq_iff _ _).mpr (hV j c i)
    change discPeriodHom _ = discPeriodHom _ at hh
    simpa only [map_mul, map_inv] using hh
  let occ (a : Fin (2 * g - 2)) := inc.copy.symm (a, 0)
  have hocc_label (a : Fin (2 * g - 2)) : (inc.copy (occ a)).1 = a :=
    congrArg Prod.fst (inc.copy.apply_symm_apply (a, 0))
  let eocc (a : Fin (2 * g - 2)) :
      pantsNielsenStabilizer P.model (D.component (inc.copy (occ a)).1).val
          (D.pants (inc.copy (occ a)).1).seed ≃*
        pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed :=
    MulEquiv.subgroupCongr (by rw [hocc_label])
  let b := fun a => (bocc (occ a).1 (occ a).2).map (eocc a)
  let W := fun a => V (occ a).1 (occ a).2
  let C := fun a => discCayleyMobius (W a)
  have hb (a : Fin (2 * g - 2)) (i : Fin 2) :
      C a * (b a i).val * (C a)⁻¹ = τ ⟨(b a i).val, (b a i).property.1⟩ :=
    hocc (occ a).1 (occ a).2 i
  refine ⟨b, C, hb, ?_⟩
  intro j c
  let a := (inc.copy (j, c)).1
  let bk := (data j c).actualBasis
  have hall (k : pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed) :
      C a * k.val * (C a)⁻¹ = τ ⟨k.val, k.property.1⟩ := by
    let k' : MulAction.stabilizer P.model.group (D.discPantsLift a) :=
      D.discPantsLift_stabilizerEquiv a k
    exact peripheral_basis_conjugacy_all
      (MulAction.stabilizer P.model.group (D.discPantsLift a))
      (D.discPantsLift_basis a (b a)) P.model.group.subtype τ (C a) (hb a) k'
  have hWpair (i : Fin 2) : realSLMobius (W a *
      FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (pairWords j c i) *
        (W a)⁻¹) = realSLMobius
          (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (pairWords j c i)) := by
    apply (discCayleyMobius_eq_iff _ _).mp
    change discPeriodHom _ = discPeriodHom _
    rw [map_mul, map_mul, map_inv]
    change C a * discCayleyMobius _ * (C a)⁻¹ = discCayleyMobius _
    rw [(data j c).actualBasis_val]
    rw [hall]
    have hword : (⟨(bk i).val, (bk i).property.1⟩ : P.model.group) =
        canonicalWordDiscDeck P (pairWords j c i) := by
      apply Subtype.ext
      exact ((data j c).actualBasis_val i).symm
    change (ρ ⟨(bk i).val, (bk i).property.1⟩).val = _
    rw [hword, hρ]
    rfl
  have he : realSLMobius (W a) = realSLMobius (V j c) :=
    original_peripheral_basis_comparison_unique _ bk _ _ _ _ (W a) (V j c)
      ((data j c).actualBasis_val 0) ((data j c).actualBasis_val 1)
      ((data j c).trace_sq 0) ((data j c).trace_sq 1)
      (hWpair 0) (hWpair 1) (hV j c 0) (hV j c 1)
  exact (discCayleyMobius_eq_iff _ _).mpr he

set_option maxHeartbeats 3200000 in
/-- Equal original complete real FN coordinates construct actual bases
and comparisons on ONE realization at each marked target. Every local
comparison uses the same complete marking homomorphism, and both joined
comparisons at every cuff are proved equal from the full real angle. -/
theorem OriginalFNRealization.exists_simultaneous_marked_pants_comparisons_of_coordinates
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
    let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
    let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
    ∃ (ρ : P.model.group ≃* Q.model.group),
      (∀ W : FreeGroup (StandardLabels g),
        ρ (canonicalWordDiscDeck P W) = canonicalWordDiscDeck Q W) ∧
    ∃ (D : OriginalFNRealization P.model inc) (E : OriginalFNRealization Q.model inc)
      (_tD : OriginalFNMarkedTransport D₀ m D) (_tE : OriginalFNMarkedTransport D₀ n E)
      (perm : Fin (3 * g - 3) → Fin 2 → Equiv.Perm (Fin 3))
      (pairWords : Fin (3 * g - 3) → Fin 2 → Fin 2 → FreeGroup (StandardLabels g))
      (joinWords : Fin (3 * g - 3) → Fin 2 → FreeGroup (StandardLabels g))
      (w : Fin (3 * g - 3) → FreeGroup (StandardLabels g))
      (reverse : Fin (3 * g - 3) → Fin 2 → Bool)
      (_hP : ∀ j, realSLMobius (evalP (w j)) ≠ 1)
      (_htP : ∀ j, 4 < (Matrix.trace (evalP (w j)).val) ^ 2)
      (_hQ : ∀ j, realSLMobius (evalQ (w j)) ≠ 1)
      (_htQ : ∀ j, 4 < (Matrix.trace (evalQ (w j)).val) ^ 2)
      (_dataP : ∀ j c, OriginalFNCoherentCopyWordData D j c (perm j c)
        (fun i => evalP (pairWords j c i)) (evalP (w j)) (evalP (joinWords j c)) (reverse j c))
      (_dataQ : ∀ j c, OriginalFNCoherentCopyWordData E j c (perm j c)
        (fun i => evalQ (pairWords j c i)) (evalQ (w j)) (evalQ (joinWords j c)) (reverse j c))
      (V : Fin (3 * g - 3) → Fin 2 → Deck)
      (b : ∀ a, FreeGroupBasis (Fin 2)
        (pantsNielsenStabilizer P.model (D.component a).val (D.pants a).seed))
      (C : Fin (2 * g - 2) → complexMobiusGroup),
      (∀ j c, perm j c 0 = (inc.copy (j, c)).2) ∧
      (∀ j, Covers P.model.halfPlaneCover (evalP (w j)) (D.cuff j).toLoop ∧
        Covers Q.model.halfPlaneCover (evalQ (w j)) (E.cuff j).toLoop) ∧
      (∀ j c i, realSLMobius (V j c * evalP (pairWords j c i) * (V j c)⁻¹) =
        realSLMobius (evalQ (pairWords j c i))) ∧
      (∀ a i, C a * (b a i).val * (C a)⁻¹ =
        (ρ ⟨(b a i).val, (b a i).property.1⟩).val) ∧
      (∀ j c, C (inc.copy (j, c)).1 = discCayleyMobius (V j c)) ∧
      ∀ j, realSLMobius (evalQ (joinWords j 0) * V j 0 * (evalP (joinWords j 0))⁻¹) =
        realSLMobius (evalQ (joinWords j 1) * V j 1 * (evalP (joinWords j 1))⁻¹) := by
  classical
  dsimp only
  obtain ⟨_Fd, ρ, _hFd, _hρaction, hρwords⟩ := P.exists_marking_whole_deck_equiv Q
  refine ⟨ρ, hρwords, ?_⟩
  obtain ⟨perm, pairWords, joinWords, w, v, reverse, hp₀, _hp₁, hvword, htargets⟩ :=
    D₀.exists_simultaneous_fixed_peripheral_data hg hgenus e
  have hgeometry (j : Fin (3 * g - 3)) :
      OriginalFNFixedFootWordGeometry D₀ hg e j (w j) (v j) := by
    intro r T
    obtain ⟨D, t, hD⟩ := htargets r T
    obtain ⟨hA, htA, hcov, hcopies⟩ := hD j
    refine ⟨D, t, hA, htA, hcov, ?_⟩
    intro c
    obtain ⟨_data, hfeet⟩ := hcopies c
    exact hfeet
  obtain ⟨D, tD, hD⟩ := htargets m P
  obtain ⟨E, tE, hE⟩ := htargets n Q
  choose hP htP hcovP hcopiesP using hD
  choose hQ htQ hcovQ hcopiesQ using hE
  choose dataP _hfeetP using hcopiesP
  choose dataQ _hfeetQ using hcopiesQ
  have hlen := OriginalFNRealization.cuff_lengths_eq_of_real_coordinates
    R hg hgenus hA hAlt D₀ Θ m n P.model Q.model D E tD tE hcoord
  obtain ⟨left, _hleft₀, htransport⟩ := originalFNBookLeftCopyTransport_proved D₀
  have hex (j : Fin (3 * g - 3)) (c : Fin 2) :=
    (dataP j c).exists_comparison_with_exact_joined_conjugacy (dataQ j c)
      (hp₀ j c) hlen (left j) (htransport m P.model D tD j) (htransport n Q.model E tE j)
      (canonicalWord_preserves_halfPlaneCover P (w j))
      (canonicalWord_preserves_halfPlaneCover Q (w j))
      (canonicalWord_preserves_halfPlaneCover P (joinWords j c))
      (canonicalWord_preserves_halfPlaneCover Q (joinWords j c))
      (hP j) (hQ j) (htP j) (htQ j) (hcovP j) (hcovQ j)
  choose V _F _hF _hK _hcl _hlabels _hcover hmain hneighbor using hex
  let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
  let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
  let J := fun j c => evalQ (joinWords j c) * V j c * (evalP (joinWords j c))⁻¹
  have hraw (j : Fin (3 * g - 3)) (c i : Fin 2) :
      realSLMobius (V j c * evalP (pairWords j c i) * (V j c)⁻¹) =
        realSLMobius (evalQ (pairWords j c i)) := by
    have hs : realSLMobius (evalP (joinWords j c)) * realSLMobius (evalP (pairWords j c 0)) *
        (realSLMobius (evalP (joinWords j c)))⁻¹ =
        if reverse j c then (realSLMobius (evalP (w j)))⁻¹ else realSLMobius (evalP (w j)) := by
      simpa only [map_mul, map_inv] using (dataP j c).main_relation
    have ht : realSLMobius (evalQ (joinWords j c)) * realSLMobius (evalQ (pairWords j c 0)) *
        (realSLMobius (evalQ (joinWords j c)))⁻¹ =
        if reverse j c then (realSLMobius (evalQ (w j)))⁻¹ else realSLMobius (evalQ (w j)) := by
      simpa only [map_mul, map_inv] using (dataQ j c).main_relation
    have hpair := peripheral_pair_conjugacy_of_joined_words
      (realSLMobius (evalP (pairWords j c 0))) (realSLMobius (evalP (pairWords j c 1)))
      (realSLMobius (evalQ (pairWords j c 0))) (realSLMobius (evalQ (pairWords j c 1)))
      (realSLMobius (evalP (w j))) (realSLMobius (evalQ (w j)))
      (realSLMobius (evalP (joinWords j c))) (realSLMobius (evalQ (joinWords j c)))
      (realSLMobius (V j c)) (reverse j c) hs ht
      (by simpa only [map_mul, map_inv] using hmain j c)
      (by simpa only [map_mul, map_inv] using hneighbor j c)
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa only [map_mul, map_inv] using hpair.1
    · simpa only [map_mul, map_inv] using hpair.2
  obtain ⟨b, C, hpair, hocc⟩ := exists_actual_pants_comparisons_of_fixed_pair_words P Q D ρ hρwords
    perm pairWords (fun j => evalP (w j)) (fun j c => evalP (joinWords j c)) reverse dataP V hraw
  refine ⟨D, E, tD, tE, perm, pairWords, joinWords, w, reverse, hP, htP, hQ, htQ,
    dataP, dataQ, V, b, C, hp₀, fun j => ⟨hcovP j, hcovQ j⟩, hraw, hpair, hocc, ?_⟩
  intro j
  have hmainJ (c : Fin 2) : realSLMobius (J j c * evalP (w j) * (J j c)⁻¹) =
      realSLMobius (evalQ (w j)) := hmain j c
  have hneighborJ (c : Fin 2) : realSLMobius (J j c * evalP (v j c) * (J j c)⁻¹) =
      realSLMobius (evalQ (v j c)) := by
    have hevalP : evalP (v j c) =
        evalP (joinWords j c) * evalP (pairWords j c 1) * (evalP (joinWords j c))⁻¹ := by
      rw [hvword j c, map_mul, map_mul, map_inv]
    have hevalQ : evalQ (v j c) =
        evalQ (joinWords j c) * evalQ (pairWords j c 1) * (evalQ (joinWords j c))⁻¹ := by
      rw [hvword j c, map_mul, map_mul, map_inv]
    rw [hevalP, hevalQ]
    exact hneighbor j c
  have hangle := congrArg (fun z :
      (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => z.2 j) hcoord
  exact D₀.given_fixed_word_comparisons_eq_of_full_angle hgenus hA hAlt φ Θ hφ hΘ
    j (w j) (v j) (hgeometry j) m n P Q (J j) hmainJ hneighborJ hangle

end LowDimensionalTopology.Geometry.Teichmuller
