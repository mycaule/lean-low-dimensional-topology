/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicLengthRigidity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicLengthUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence

/-! Equal original real coordinates produce actual analytic comparisons
on every entire intrinsic pants extension. The target realizations and
marked transports are constructed, and every boundary label is retained.
Agreement across paired cuffs and the global marking homotopy remain
separate geometric steps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- The literal coordinate-rigidity input produces both target pants
realizations and whole analytic, label-preserving comparisons piece by
piece. No target realization or comparison certificate is assumed. -/
theorem OriginalFNRealization.exists_piecewise_analytic_comparisons_of_real_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (m n : MarkedRiemannSurface.{0, 0} R)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩) :
    let N := (chosenCanonicalModel hA m).model
    let P := (chosenCanonicalModel hA n).model
    ∃ (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
      (_tD : OriginalFNMarkedTransport D₀ m D) (_tE : OriginalFNMarkedTransport D₀ n E)
      (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension),
      (∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
        (E.pants a).riemannSurface.toRiemannAtlas (F a)) ∧
      (∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel) ∧
      (∀ a, F a '' closure (D.pants a).kernel = closure (E.pants a).kernel) ∧
      (∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) ∧
      ∀ a, ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ z, (E.pants a).model.halfPlaneCover (A • z) =
          F a ((D.pants a).model.halfPlaneCover z)) ∧
        ∀ x y, (E.pants a).model.distance (F a x) (F a y) =
          (D.pants a).model.distance x y := by
  classical
  let N := (chosenCanonicalModel hA m).model
  let P := (chosenCanonicalModel hA n).model
  obtain ⟨⟨D, tD⟩⟩ := D₀.exists_marked_realization hg hgenus m N
  obtain ⟨⟨E, tE⟩⟩ := D₀.exists_marked_realization hg hgenus n P
  have hlen := D₀.cuff_lengths_eq_of_real_coordinates R hg hgenus hA hAlt Θ
    m n N P D E tD tE hcoord
  have hpiece (a : Fin (2 * g - 2)) :=
    (D.pants a).exists_analytic_comparison_of_cuff_lengths (E.pants a)
      (D.intrinsic_cuff_lengths_eq_of_cuff_lengths E hlen a)
  choose F hF hK hclosed hlabel hiso using hpiece
  exact ⟨D, E, tD, tE, F, hF, hK, hclosed, hlabel, hiso⟩

end LowDimensionalTopology.Geometry.Teichmuller
