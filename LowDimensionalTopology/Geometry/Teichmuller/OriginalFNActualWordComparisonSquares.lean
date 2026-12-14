/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualWordComparisons

/-! Retain the exact ambient projection-cover identities of the actual
word-compatible realizations, together with their whole native comparison
squares. These identities are derived from the same constructed canonical
intrinsic models and are not extra input certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 2800000 in
/-- The same actual word-comparison construction retains both entire
projection-cover squares to the prescribed canonical ambient models. -/
theorem OriginalFNRealization.exists_fixed_word_actual_pants_comparison_squares
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)) (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v joinWords : Fin 2 → FreeGroup (StandardLabels g)),
      OriginalFNFixedFootWordGeometry D₀ hg e j w v ∧
      ∀ (m n : MarkedRiemannSurface.{0, 0} R)
        (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n),
        originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
        originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
            ⟨TeichmullerSpace.mk n, rfl⟩⟩ →
        ∃ (D : OriginalFNRealization P.model inc) (E : OriginalFNRealization Q.model inc)
          (_tD : OriginalFNMarkedTransport D₀ m D) (_tE : OriginalFNMarkedTransport D₀ n E)
          (C : Fin 2 → Deck)
          (F : ∀ c, (D.pants (inc.copy (j, c)).1).Extension ≃ₜ (E.pants (inc.copy (j, c)).1).Extension),
          let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
          let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
          (∀ c, realSLMobius (C c * evalP w * (C c)⁻¹) = realSLMobius (evalQ w)) ∧
          (∀ c, realSLMobius (C c * evalP (v c) * (C c)⁻¹) = realSLMobius (evalQ (v c))) ∧
          (∀ c, RiemannAnalyticMap (D.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas
            (E.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas (F c)) ∧
          (∀ c, F c '' (D.pants (inc.copy (j, c)).1).kernel = (E.pants (inc.copy (j, c)).1).kernel) ∧
          (∀ c, F c '' closure (D.pants (inc.copy (j, c)).1).kernel =
            closure (E.pants (inc.copy (j, c)).1).kernel) ∧
          (∀ c i, F c '' range ((D.pants (inc.copy (j, c)).1).cuff i).curve =
            range ((E.pants (inc.copy (j, c)).1).cuff i).curve) ∧
          (∀ c u, (D.pants (inc.copy (j, c)).1).projection
            ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u) = P.model.halfPlaneCover u) ∧
          (∀ c u, (E.pants (inc.copy (j, c)).1).projection
            ((E.pants (inc.copy (j, c)).1).model.halfPlaneCover u) = Q.model.halfPlaneCover u) ∧
          ∀ c u, (E.pants (inc.copy (j, c)).1).model.halfPlaneCover
              (((evalQ (joinWords c))⁻¹ * C c * evalP (joinWords c)) • u) =
            F c ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u) := by
  classical
  obtain ⟨perm, pairWords, joinWords, w, v, reverse, hp₀, _hp₁, hvword, htargets⟩ :=
    D₀.exists_fixed_selected_foot_words_with_peripheral_data hg hgenus e j
  refine ⟨w, v, joinWords, ?_, ?_⟩
  · intro m P
    obtain ⟨D, t, hA, htA, hcov, hcopy⟩ := htargets m P
    refine ⟨D, t, hA, htA, hcov, ?_⟩
    intro c
    obtain ⟨_data, hgeometry⟩ := hcopy c
    exact hgeometry
  · intro m n P Q hcoord
    obtain ⟨D, tD, hAP, htAP, hcovP, hcopyP⟩ := htargets m P
    obtain ⟨E, tE, hAQ, htAQ, hcovQ, hcopyQ⟩ := htargets n Q
    choose dataP _hfeetP using hcopyP
    choose dataQ _hfeetQ using hcopyQ
    have hlen := OriginalFNRealization.cuff_lengths_eq_of_real_coordinates
      R hg hgenus hA hAlt D₀ Θ m n P.model Q.model D E tD tE hcoord
    obtain ⟨left, _hleft₀, htransport⟩ := originalFNBookLeftCopyTransport_proved D₀
    have hex (c : Fin 2) := (dataP c).exists_comparison_with_exact_joined_conjugacy (dataQ c)
      (hp₀ c) hlen (left j) (htransport m P.model D tD j) (htransport n Q.model E tE j)
      (canonicalWord_preserves_halfPlaneCover P w) (canonicalWord_preserves_halfPlaneCover Q w)
      (canonicalWord_preserves_halfPlaneCover P (joinWords c))
      (canonicalWord_preserves_halfPlaneCover Q (joinWords c)) hAP hAQ htAP htAQ hcovP hcovQ
    choose V F hF hK hcl hlabels hcover hmain hneighbor using hex
    let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
    let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
    let C (c : Fin 2) := evalQ (joinWords c) * V c * (evalP (joinWords c))⁻¹
    have hevalP (c : Fin 2) : evalP (v c) =
        evalP (joinWords c) * evalP (pairWords c 1) * (evalP (joinWords c))⁻¹ := by
      rw [hvword c, map_mul, map_mul, map_inv]
    have hevalQ (c : Fin 2) : evalQ (v c) =
        evalQ (joinWords c) * evalQ (pairWords c 1) * (evalQ (joinWords c))⁻¹ := by
      rw [hvword c, map_mul, map_mul, map_inv]
    refine ⟨D, E, tD, tE, C, F, hmain, ?_, hF, hK, hcl, hlabels, ?_, ?_, ?_⟩
    · intro c
      rw [hevalP, hevalQ]
      exact hneighbor c
    · intro c u
      rw [(dataP c).model_eq]
      exact (D.pants (inc.copy (j, c)).1).projection_eq (originalSLDiscCoordinate u)
    · intro c u
      rw [(dataQ c).model_eq]
      exact (E.pants (inc.copy (j, c)).1).projection_eq (originalSLDiscCoordinate u)
    · intro c u
      have he : (evalQ (joinWords c))⁻¹ * C c * evalP (joinWords c) = V c := by
        dsimp only [C]
        group
      change (E.pants (inc.copy (j, c)).1).model.halfPlaneCover
          (((evalQ (joinWords c))⁻¹ * C c * evalP (joinWords c)) • u) =
        F c ((D.pants (inc.copy (j, c)).1).model.halfPlaneCover u)
      rw [he]
      exact hcover c u

end LowDimensionalTopology.Geometry.Teichmuller
