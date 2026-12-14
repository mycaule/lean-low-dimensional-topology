/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! # Actual analytic length and real-twist coordinates from a reference

The complete proved phase theorem supplies the former regularity input.
The original model-availability assumption and chosen reference remain
explicit. Coordinate bijectivity and gluing are separate obligations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)

/-- Every admissible continuous real branch of the actual phase yields
the original analytic length-angle map; its phase regularity is proved. -/
theorem originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) :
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
            ⟨TeichmullerSpace.mk m, rfl⟩⟩).2 j) = D.phase j :=
  originalFNRealCoordinateMap_analytic_and_coordinates R hg hgenus hA hAlt D₀
    (originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt) φ Θ hφ hΘ

/-- One whole-image analytic real coordinate map, normalized at any
actual Fricke basepoint, with exact length and phase at every target. -/
theorem exists_originalFNAnalyticRealCoordinates_from_reference
    (t₀ : nativeFrickeImage hA) :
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
            ⟨TeichmullerSpace.mk m, rfl⟩⟩).2 j) = D.phase j :=
  exists_originalFNAnalyticRealCoordinates R hg hgenus hA hAlt D₀
    (originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt) t₀

end LowDimensionalTopology.Geometry.Teichmuller
