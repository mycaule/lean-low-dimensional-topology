/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedTargetWordComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNComparisonUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticComparisonWholeProjection

/-! The same already assembled analytic global map has the actual joined
SL comparisons as WHOLE canonical covering lifts. Fixed-target comparison
uniqueness and analytic continuation retain that very map; no global marked
homotopy or chamber-assignment identification is assumed or concluded. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option maxHeartbeats 1800000 in
/-- Equal original real coordinates give actual projectively equal joined SL lifts of
the SAME supplied analytic global map on the whole canonical half-plane.
The fixed original main and neighboring word conjugacies are retained.
The input global map is matched only on the actual open pants kernels. -/
theorem OriginalFNRealization.exists_actual_global_word_lifts_of_coordinates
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
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (L : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization L inc)
    (tD : OriginalFNMarkedTransport D₀ m D) (tE : OriginalFNMarkedTransport D₀ n E)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (G : m.carrier → n.carrier)
    (hG : RiemannAnalyticMap m.surface.toRiemannAtlas n.surface.toRiemannAtlas G)
    (hsquare : ∀ a x, x ∈ (D.pants a).kernel → G ((D.pants a).projection x) =
      (E.pants a).projection (F a x))
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩)
    (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)) (C : Fin 2 → Deck),
      OriginalFNFixedFootWordGeometry D₀ hg e j w v ∧
      realSLMobius (C 0) = realSLMobius (C 1) ∧
      (∀ c, realSLMobius (C c * FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w *
        (C c)⁻¹) = realSLMobius (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) w)) ∧
      (∀ c, realSLMobius (C c * FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v c) *
        (C c)⁻¹) = realSLMobius (FreeGroup.lift (fun z => Q.matrices ((edgeLabelEquiv g).symm z)) (v c))) ∧
      ∀ c u, G (P.model.halfPlaneCover u) = Q.model.halfPlaneCover (C c • u) := by
  obtain ⟨w, v, joins, hgeometry, hcompare⟩ :=
    D₀.exists_word_comparisons_on_fixed_realizations R hg hgenus hA hAlt φ Θ hφ hΘ j
  obtain ⟨Dold, _Eold, _tDold, _tEold, C, U, H, heq, hmain, hneighbor,
      hH, hHK, _hHcl, hHlabel, _hUK, hphysical⟩ := hcompare m n P Q N L D E tD tE hcoord
  obtain ⟨left, _hleft₀, htransport⟩ := originalFNBookLeftCopyTransport_proved D₀
  have hsame (c : Fin 2) : F (inc.copy (j, c)).1 = H c :=
    D.analytic_comparison_unique_of_common_left E F (inc.copy (j, c)).1 (H c)
      hF (hH c) hK (hHK c) hlabel (hHlabel c) left (htransport m N D tD) (htransport n L E tE)
  have hwhole (c : Fin 2) : ∀ x,
      G ((D.pants (inc.copy (j, c)).1).projection x) =
        (E.pants (inc.copy (j, c)).1).projection (F (inc.copy (j, c)).1 x) :=
    (D.pants (inc.copy (j, c)).1).analytic_comparison_projection_of_kernel
      (E.pants (inc.copy (j, c)).1) G (F (inc.copy (j, c)).1) hG (hF _) (hsquare _)
  refine ⟨w, v, C, hgeometry, heq, hmain, hneighbor, ?_⟩
  intro c u
  let z := U c ((Dold.pants (inc.copy (j, c)).1).model.halfPlaneCover
    (((FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z))) (joins c))⁻¹ • u))
  have hx : (D.pants (inc.copy (j, c)).1).projection z = P.model.halfPlaneCover u := (hphysical c u).1
  have hy : (E.pants (inc.copy (j, c)).1).projection (H c z) = Q.model.halfPlaneCover (C c • u) :=
    (hphysical c u).2
  calc
    G (P.model.halfPlaneCover u) = G ((D.pants (inc.copy (j, c)).1).projection z) := congrArg G hx.symm
    _ = (E.pants (inc.copy (j, c)).1).projection (F (inc.copy (j, c)).1 z) := hwhole c z
    _ = (E.pants (inc.copy (j, c)).1).projection (H c z) :=
      congrArg (fun f => (E.pants (inc.copy (j, c)).1).projection (f z)) (hsame c)
    _ = Q.model.halfPlaneCover (C c • u) := hy

end LowDimensionalTopology.Geometry.Teichmuller
