/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualWordComparisonSquares
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNComparisonTargetTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedWordComparison

/-! Keep fixed actual realizations at both marked targets while retaining
the old word construction's native domains and joins. The original complete
real angle identifies the two actual ambient SL matrices; their whole
projection squares are transported to the fixed intrinsic models. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 2800000 in
/-- Both pants comparisons live on the supplied fixed actual realizations.
Their old native domains and joining words remain explicit in the full
canonical-cover squares, so no exchange of per-cuff existential choices is
made. All two-word and real-angle comparison premises are produced. -/
theorem OriginalFNRealization.exists_word_comparisons_on_fixed_realizations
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
        (P : NormalizedCanonicalFuchsianModel hg e m) (Q : NormalizedCanonicalFuchsianModel hg e n)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (L : HyperbolicSurfaceModel n.surface.toRiemannSurface)
        (Dfix : OriginalFNRealization N inc) (Efix : OriginalFNRealization L inc)
        (_tDfix : OriginalFNMarkedTransport D₀ m Dfix) (_tEfix : OriginalFNMarkedTransport D₀ n Efix),
        originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
        originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
            ⟨TeichmullerSpace.mk n, rfl⟩⟩ →
        ∃ (Dold : OriginalFNRealization P.model inc) (Eold : OriginalFNRealization Q.model inc)
          (_tD : OriginalFNMarkedTransport D₀ m Dold) (_tE : OriginalFNMarkedTransport D₀ n Eold)
          (C : Fin 2 → Deck)
          (U : ∀ c, (Dold.pants (inc.copy (j, c)).1).Extension ≃ₜ
            (Dfix.pants (inc.copy (j, c)).1).Extension)
          (H : ∀ c, (Dfix.pants (inc.copy (j, c)).1).Extension ≃ₜ
            (Efix.pants (inc.copy (j, c)).1).Extension),
          let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
          let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
          realSLMobius (C 0) = realSLMobius (C 1) ∧
          (∀ c, realSLMobius (C c * evalP w * (C c)⁻¹) = realSLMobius (evalQ w)) ∧
          (∀ c, realSLMobius (C c * evalP (v c) * (C c)⁻¹) = realSLMobius (evalQ (v c))) ∧
          (∀ c, RiemannAnalyticMap (Dfix.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas
            (Efix.pants (inc.copy (j, c)).1).riemannSurface.toRiemannAtlas (H c)) ∧
          (∀ c, H c '' (Dfix.pants (inc.copy (j, c)).1).kernel = (Efix.pants (inc.copy (j, c)).1).kernel) ∧
          (∀ c, H c '' closure (Dfix.pants (inc.copy (j, c)).1).kernel =
            closure (Efix.pants (inc.copy (j, c)).1).kernel) ∧
          (∀ c i, H c '' range ((Dfix.pants (inc.copy (j, c)).1).cuff i).curve =
            range ((Efix.pants (inc.copy (j, c)).1).cuff i).curve) ∧
          (∀ c, U c '' (Dold.pants (inc.copy (j, c)).1).kernel = (Dfix.pants (inc.copy (j, c)).1).kernel) ∧
          ∀ c u,
            (Dfix.pants (inc.copy (j, c)).1).projection
              (U c ((Dold.pants (inc.copy (j, c)).1).model.halfPlaneCover ((evalP (joinWords c))⁻¹ • u))) =
                P.model.halfPlaneCover u ∧
            (Efix.pants (inc.copy (j, c)).1).projection
              (H c (U c ((Dold.pants (inc.copy (j, c)).1).model.halfPlaneCover
                ((evalP (joinWords c))⁻¹ • u)))) = Q.model.halfPlaneCover (C c • u) := by
  classical
  obtain ⟨w, v, joinWords, hgeometry, hcompare⟩ :=
    D₀.exists_fixed_word_actual_pants_comparison_squares R hg hgenus hA hAlt Θ j
  refine ⟨w, v, joinWords, hgeometry, ?_⟩
  intro m n P Q N L Dfix Efix tDfix tEfix hcoord
  obtain ⟨Dold, Eold, tDold, tEold, C, F, hmain, hneighbor, hF, hK, hcl, hlabels,
      hprojD, hprojE, hcover⟩ := hcompare m n P Q hcoord
  have hangle := congrArg (fun z :
      (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => z.2 j) hcoord
  change Θ _ j = Θ _ j at hangle
  have heq := D₀.given_fixed_word_comparisons_eq_of_full_angle hgenus hA hAlt φ Θ hφ hΘ
    j w v hgeometry m n P Q C hmain hneighbor hangle
  have htrans (c : Fin 2) := tDold.exists_comparison_on_fixed_realizations tDfix tEold tEfix
    (inc.copy (j, c)).1 (F c) (hF c) (hK c) (hlabels c)
  choose U H _hUana hHana hUproj hUK _hUcl hHK hHcl hHlabels hphysical using htrans
  let evalP := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))
  let evalQ := FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z))
  refine ⟨Dold, Eold, tDold, tEold, C, U, H, heq, hmain, hneighbor, hHana,
    hHK, hHcl, hHlabels, hUK, ?_⟩
  intro c u
  let kP := evalP (joinWords c)
  let kQ := evalQ (joinWords c)
  have hdeckP (z : ℍ) : P.model.halfPlaneCover (kP⁻¹ • z) = P.model.halfPlaneCover z := by
    simpa only [kP, evalP, map_inv] using
      canonicalWord_preserves_halfPlaneCover P ((joinWords c)⁻¹) z
  have hdeckQ (z : ℍ) : Q.model.halfPlaneCover (kQ⁻¹ • z) = Q.model.halfPlaneCover z := by
    simpa only [kQ, evalQ, map_inv] using
      canonicalWord_preserves_halfPlaneCover Q ((joinWords c)⁻¹) z
  constructor
  · rw [hUproj c, hprojD c]
    exact hdeckP u
  · rw [hphysical c]
    rw [← hcover c (kP⁻¹ • u), hprojE c]
    change Q.model.halfPlaneCover ((kQ⁻¹ * C c * kP) • (kP⁻¹ • u)) = Q.model.halfPlaneCover (C c • u)
    rw [mul_smul, smul_inv_smul, mul_smul]
    exact hdeckQ (C c • u)

end LowDimensionalTopology.Geometry.Teichmuller
