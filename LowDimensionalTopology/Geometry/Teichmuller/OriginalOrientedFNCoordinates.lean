/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticReferenceExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedCanonicalModelsAvailable
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-! The original orientation-compatible cut supplies both normalized models
and the actual last-pair alternation. Analytic original FN coordinates retain
the same model, real basepoint branches, full BV phases, and target realizations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- Original analytic FN coordinates from the actual positive cut, without
supplied model availability, axis alternation, pants reference, or regularity. -/
theorem exists_original_fn_analytic_coordinates_of_orientedCut
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {p : X}
    (cut : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)
    (t₀ : nativeFrickeImage (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg cut)) :
    let hA := canonicalNormalizedModelsAvailable_of_originalOrientedCut hg cut
    let hAlt := fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc),
    ∃ (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
      (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)),
      (∀ j, (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ t₀).2 j =
        Complex.arg (φ t₀ j)) ∧
      (∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) ∧
      AnalyticOnNhd ℝ (originalFNRealCoordinateZeroExtension R hg hgenus hA hAlt D₀ Θ)
        (nativeFrickeImage hA) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
        (j : Fin (3 * g - 3)),
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩).1 j : ℝ) = (D.cuff j).length.toReal ∧
        Circle.exp ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
          ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
            ⟨TeichmullerSpace.mk m, rfl⟩⟩).2 j) = D.phase j := by
  exact exists_original_fn_analytic_reference_coordinates R hg hgenus M
    (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg cut)
    (fun m => (chosenCanonicalModel
      (canonicalNormalizedModelsAvailable_of_originalOrientedCut hg cut) m).canonicalLastPairAxisAlternation)
    t₀

end LowDimensionalTopology.Geometry.Teichmuller
