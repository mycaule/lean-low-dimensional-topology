/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualWordComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedWordComparison

/-! The original full REAL angle identifies the two actual joined SL
comparisons. Their whole pants maps, native covering squares and the exact
same fixed main and neighboring words are retained in the output. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1400000 in
/-- Equal full original real FN coordinates produce actual pants
comparisons with equal projective joined SL matrices across the two copies.
No word-conjugacy, integer, target-foot or gluing certificate is an input. -/
theorem OriginalFNRealization.exists_fixed_word_coherent_pants_comparisons_of_coordinates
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
    (j : Fin (3 * g - 3)) :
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
          realSLMobius (C 0) = realSLMobius (C 1) ∧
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
  obtain ⟨w, v, joinWords, hgeometry, hcompare⟩ :=
    D₀.exists_fixed_word_actual_pants_comparisons_of_coordinates R hg hgenus hA hAlt Θ j
  refine ⟨w, v, joinWords, hgeometry, ?_⟩
  intro m n P Q hcoord
  obtain ⟨D, E, tD, tE, C, F, hmain, hneighbor, hF, hK, hcl, hlabel, hcover⟩ :=
    hcompare m n P Q hcoord
  have hangle := congrArg (fun z :
      (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => z.2 j) hcoord
  change Θ _ j = Θ _ j at hangle
  have heq := D₀.given_fixed_word_comparisons_eq_of_full_angle hgenus hA hAlt φ Θ hφ hΘ
    j w v hgeometry m n P Q C hmain hneighbor hangle
  exact ⟨D, E, tD, tE, C, F, hmain, hneighbor, heq, hF, hK, hcl, hlabel, hcover⟩

end LowDimensionalTopology.Geometry.Teichmuller
