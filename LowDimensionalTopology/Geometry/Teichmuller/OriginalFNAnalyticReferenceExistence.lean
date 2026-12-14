/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProvedRealCoordinates

/-! # Actual analytic FN coordinates without a supplied reference realization

The genuine original standard pants construction supplies the initial
reference, and the proved whole-image phase theorem supplies regularity.
The exact lengths, full original BV phases and basepoint real branches
are retained. Canonical model availability remains explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- An actual original reference and analytic real coordinates exist,
normalized at any specified Fricke basepoint and correct at every compatible
target realization. No initial pants realization or phase regularity is assumed. -/
theorem exists_original_fn_analytic_reference_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (t₀ : nativeFrickeImage hA) :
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
  obtain ⟨inc, ⟨D₀⟩⟩ := exists_original_fn_realization R hg hgenus M
  exact ⟨inc, D₀, exists_originalFNAnalyticRealCoordinates_from_reference
    R hg hgenus hA hAlt D₀ t₀⟩

end LowDimensionalTopology.Geometry.Teichmuller
