/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCopyComparisonPhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPhaseMatching
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport

/-! Equal original real FN coordinates make the actual whole pants
comparisons agree pointwise across every global cuff. The two incident
copy labels remain separate even in a self-gluing. No global gluing or
ambient comparison is assumed in this boundary compatibility step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

section Comparisons
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)

include hF hK

/-- The literal selected shortest foot is transported by the actual cuff
trace map of its own copy. Both ordered endpoint labels are retained. -/
theorem OriginalFNRealization.copyCuffTraceComparison_foot
    (s : Fin (3 * g - 3) × Fin 2) :
    D.copyCuffTraceComparison E F hlabel s (D.foot s) = E.foot s := by
  apply Subtype.ext
  have hh := D.copyCuffTraceComparison_apply_projection E F hlabel s
    ⟨(D.seam s).curve 0, D.seam_start s⟩ (D.foot s) rfl
  exact hh.trans (D.foot_value_eq_of_intrinsic_analytic_comparisons E F hF hK hlabel s).symm

/-- Matching actual book-left conventions and equal ordered seam phases
force the two separately indexed cuff maps to agree at every global point. -/
theorem OriginalFNRealization.copyCuffTraceComparisons_eq_of_common_left_and_phase
    (left : Fin (3 * g - 3) → Fin 2)
    (hleftD : ∀ j, OriginalFNCopyLeftGerm D j (left j))
    (hleftE : ∀ j, OriginalFNCopyLeftGerm E j (left j))
    (hphase : ∀ j, D.phase j = E.phase j) (j : Fin (3 * g - 3)) :
    (D.copyCuffTraceComparison E F hlabel (j, 0) :
      range (D.cuff j).curve → range (E.cuff j).curve) =
    (D.copyCuffTraceComparison E F hlabel (j, 1) :
      range (D.cuff j).curve → range (E.cuff j).curve) := by
  exact originalCuff_maps_eq_of_ordered_phase (D.cuff j) (E.cuff j) (D.simple j) (E.simple j)
    (D.copyCuffTraceComparison E F hlabel (j, 0)) (D.copyCuffTraceComparison E F hlabel (j, 1))
    (D.copyCuffTraceComparison_preserves_phase E F hF hK hlabel j 0 (left j) (hleftD j) (hleftE j))
    (D.copyCuffTraceComparison_preserves_phase E F hF hK hlabel j 1 (left j) (hleftD j) (hleftE j))
    (D.foot (j, 0)) (D.foot (j, 1)) (E.foot (j, 0)) (E.foot (j, 1))
    (D.copyCuffTraceComparison_foot E F hF hK hlabel (j, 0))
    (D.copyCuffTraceComparison_foot E F hF hK hlabel (j, 1)) (hphase j)

end Comparisons

/-- Actual marked transports from a common reference supply the matching
book-left convention internally. Equal actual phases then make the whole
pants comparisons agree across each global cuff, without a gluing premise. -/
theorem OriginalFNRealization.copyCuffTraceComparisons_eq_of_marked_phase
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc)
    (m n : MarkedRiemannSurface.{0, 0} R)
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {P : HyperbolicSurfaceModel n.surface.toRiemannSurface}
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
    (tD : OriginalFNMarkedTransport D₀ m D) (tE : OriginalFNMarkedTransport D₀ n E)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hphase : ∀ j, D.phase j = E.phase j) (j : Fin (3 * g - 3)) :
    (D.copyCuffTraceComparison E F hlabel (j, 0) :
      range (D.cuff j).curve → range (E.cuff j).curve) =
    (D.copyCuffTraceComparison E F hlabel (j, 1) :
      range (D.cuff j).curve → range (E.cuff j).curve) := by
  obtain ⟨left, _hsource, htransport⟩ := originalFNBookLeftCopyTransport_proved D₀
  exact D.copyCuffTraceComparisons_eq_of_common_left_and_phase E F hF hK hlabel left
    (htransport m N D tD) (htransport n P E tE) hphase j

/-- The full real-coordinate equality appearing in original marked FN
rigidity gives pointwise agreement of the two actual intrinsic boundary
maps on every global cuff. All phase, side and selected-foot matching are
proved from the original marked transports and whole analytic comparisons. -/
theorem OriginalFNRealization.copyCuffTraceComparisons_eq_of_real_coordinates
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
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (m n : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
    (tD : OriginalFNMarkedTransport D₀ m D) (tE : OriginalFNMarkedTransport D₀ n E)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩)
    (j : Fin (3 * g - 3)) :
    (D.copyCuffTraceComparison E F hlabel (j, 0) :
      range (D.cuff j).curve → range (E.cuff j).curve) =
    (D.copyCuffTraceComparison E F hlabel (j, 1) :
      range (D.cuff j).curve → range (E.cuff j).curve) := by
  exact D₀.copyCuffTraceComparisons_eq_of_marked_phase m n D E tD tE F hF hK hlabel
    (OriginalFNRealization.phases_eq_of_real_coordinates R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
      m n N P D E tD tE hcoord) j

end LowDimensionalTopology.Geometry.Teichmuller
