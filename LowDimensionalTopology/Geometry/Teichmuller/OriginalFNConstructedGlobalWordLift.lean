/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualGlobalWordLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoordinatePieceComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffBoundaryCompatibility
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticPantsGluing

/-! Equal original real coordinates construct one analytic global homeomorphism
and its projectively equal, fixed-word-compatible canonical covering lifts.
No global comparison or marking homotopy certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1800000 in
/-- The original coordinate data themselves produce the same analytic global
map and the whole canonical covering squares for every original cuff. This
statement retains the original phase branch and does not claim a marking homotopy. -/
theorem OriginalFNRealization.exists_analytic_global_word_lifts_of_coordinates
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
    ∃ G : m.carrier ≃ₜ n.carrier,
      RiemannAnalyticMap m.surface.toRiemannAtlas n.surface.toRiemannAtlas G ∧
      ∀ j : Fin (3 * g - 3),
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)) (C : Fin 2 → Deck),
      OriginalFNFixedFootWordGeometry D₀ hg e j w v ∧
      realSLMobius (C 0) = realSLMobius (C 1) ∧
      (∀ c, realSLMobius (C c * FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w *
        (C c)⁻¹) = realSLMobius (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) w)) ∧
      (∀ c, realSLMobius (C c * FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v c) *
        (C c)⁻¹) = realSLMobius (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (v c))) ∧
      ∀ c u, G (P.model.halfPlaneCover u) = Q.model.halfPlaneCover (C c • u) := by
  obtain ⟨D, E, tD, tE, F, hF, hK, _hclosed, hlabel, _hiso⟩ :=
    D₀.exists_piecewise_analytic_comparisons_of_real_coordinates R hg hgenus hA hAlt Θ m n hcoord
  have hmatch := D₀.copyCuffTraceComparisons_eq_of_real_coordinates R hg hgenus hA hAlt
    φ Θ hφ hΘ m n (chosenCanonicalModel hA m).model (chosenCanonicalModel hA n).model
    D E tD tE F hF hK hlabel hcoord
  obtain ⟨G, hG, hsquare, _hcomponent, _hcuff⟩ :=
    D.exists_analytic_homeomorph_of_matched_pants E F hF hK hlabel hmatch
  refine ⟨G, hG, ?_⟩
  intro j
  exact D₀.exists_actual_global_word_lifts_of_coordinates R hg hgenus hA hAlt φ Θ hφ hΘ
    m n P Q (chosenCanonicalModel hA m).model (chosenCanonicalModel hA n).model
    D E tD tE F hF hK hlabel G hG
    (fun a x hx => hsquare a ⟨x, subset_closure hx⟩) hcoord j

end LowDimensionalTopology.Geometry.Teichmuller
