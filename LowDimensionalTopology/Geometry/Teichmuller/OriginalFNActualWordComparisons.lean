/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoherentComparisonConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport

/-! Produce actual whole pants comparisons simultaneously conjugating the
same fixed source main and neighboring words at two marked points with equal
original real FN coordinates. All coherent peripheral data, joins, original
full periods and common book-left conventions are constructed internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The original complete actual selected-foot geometry of two fixed
source neighboring words. This is the literal existing full-word contract. -/
def OriginalFNFixedFootWordGeometry
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (j : Fin (3 * g - 3)) (w : FreeGroup (StandardLabels g))
    (v : Fin 2 → FreeGroup (StandardLabels g)) : Prop :=
  ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
    ∃ (D : OriginalFNRealization P.model inc) (_t : OriginalFNMarkedTransport D₀ m D),
      let A := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w
      ∃ (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2),
        Covers P.model.halfPlaneCover A (D.cuff j).toLoop ∧
        ∀ c : Fin 2,
          let B := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v c)
          ∃ (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
            (u z : ℍ) (N : HalfPlaneLine),
            P.model.halfPlaneCover u = (D.foot (j, c)).val ∧ u ≠ z ∧
            (hHyperbolicAxis A hA htA).OrthogonalAt N u ∧
            (hHyperbolicAxis B hB htB).OrthogonalAt N z ∧
            hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB

set_option maxHeartbeats 2800000 in
/-- Equal prescribed original real coordinates produce two actual
word-compatible original realizations and whole analytic comparisons on
both incident pants. The actual joined SL matrices simultaneously conjugate
the same main and selected-neighbor words, without a conjugacy certificate. -/
theorem OriginalFNRealization.exists_fixed_word_actual_pants_comparisons_of_coordinates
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
    refine ⟨D, E, tD, tE, C, F, hmain, ?_, hF, hK, hcl, hlabels, ?_⟩
    · intro c
      rw [hevalP, hevalQ]
      exact hneighbor c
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
