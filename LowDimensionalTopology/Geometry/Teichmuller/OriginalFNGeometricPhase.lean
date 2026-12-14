/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRepresentativeIndependence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFamilyPhaseCoordinates

/-! The actual original geometric cuff phase exists before proving its
regularity. The produced whole marked family and the proved representative
and choice independence give its literal value at every actual realization.
The unchanged original phase contract is therefore equivalent to real
analyticity of this one specified literal geometric phase.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- The literal full BV phase of the produced original geometric family,
defined on the entire original Fricke image without a regularity premise. -/
def originalFNGeometricPhase
    (t : nativeFrickeImage hA) (j : Fin (3 * g - 3)) : Circle :=
  originalFNFamilyPhase hA hAlt D₀ (originalFNGeometricFamily D₀ hg hgenus hA) t j

/-- Its exact original zero extension, used in the registered analytic
contract. The phase on the image is the actual BV arclength phase. -/
def originalFNGeometricPhaseZeroExtension
    (j : Fin (3 * g - 3)) (x : Fin (6 * g - 6) → ℝ) : ℂ := by
  classical
  exact if hx : x ∈ nativeFrickeImage hA then
    (originalFNGeometricPhase D₀ hg hgenus hA hAlt ⟨x, hx⟩ j : ℂ) else 0

/-- Every admissible geometric family has the same actual full BV phase
on the entire original Fricke image, before proving any regularity. -/
theorem originalFNFamilyPhase_eq_geometricPhase
    (A : OriginalFNGeometricFamily hA D₀)
    (t : nativeFrickeImage hA) (j : Fin (3 * g - 3)) :
    originalFNFamilyPhase hA hAlt D₀ A t j =
      originalFNGeometricPhase D₀ hg hgenus hA hAlt t j := by
  let := nativeFrickeTopology hA
  let m := Quotient.out ((nativeFrickeHomeomorph hA hAlt).symm t)
  change (A m).1.phase j = (originalFNGeometricFamily D₀ hg hgenus hA m).1.phase j
  exact (A m).2.phase_eq_of_same_marked
    (originalFNGeometricFamily D₀ hg hgenus hA m).2 j

/-- The produced geometric phase evaluates to the precise phase of every
actual compatible marked realization in every admissible original model. -/
theorem originalFNGeometricPhase_coordinates
    (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (t : OriginalFNMarkedTransport D₀ m D)
    (j : Fin (3 * g - 3)) :
    originalFNGeometricPhase D₀ hg hgenus hA hAlt
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j := by
  let A := originalFNGeometricFamily D₀ hg hgenus hA
  have hrep := originalFNGeometricFamily_representative_independent hA D₀ A
  exact (originalFNFamilyPhase_coordinates hA hAlt D₀ A hrep m j).trans
    ((A m).2.phase_eq_of_same_marked t j)

/-- All actual geometry, representative independence and choice
independence in the unchanged original phase contract are proved. Its
remaining mathematical content is exactly real analyticity of the same
literal geometric BV phase on the whole original Fricke image. -/
theorem originalFNTwistPhaseAnalytic_iff_geometricPhase_analytic :
    Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀ ↔
      ∀ j, AnalyticOnNhd ℝ (originalFNGeometricPhaseZeroExtension D₀ hg hgenus hA hAlt j)
        (nativeFrickeImage hA) := by
  classical
  constructor
  · rintro ⟨A, _hrep, _hchoices, hreg⟩ j
    have he : (fun x : Fin (6 * g - 6) → ℝ =>
        if hx : x ∈ nativeFrickeImage hA then
          (originalFNFamilyPhase hA hAlt D₀ A ⟨x, hx⟩ j : ℂ) else 0) =
        originalFNGeometricPhaseZeroExtension D₀ hg hgenus hA hAlt j := by
      funext x
      by_cases hx : x ∈ nativeFrickeImage hA
      · simp only [originalFNGeometricPhaseZeroExtension, dite_eq_left hx]
        exact congrArg (fun z : Circle => (z : ℂ))
          (originalFNFamilyPhase_eq_geometricPhase D₀ hg hgenus hA hAlt A ⟨x, hx⟩ j)
      · simp only [originalFNGeometricPhaseZeroExtension, dite_eq_right hx]
    rw [← he]
    exact hreg j
  · intro hreg
    let A := originalFNGeometricFamily D₀ hg hgenus hA
    refine ⟨A, originalFNGeometricFamily_representative_independent hA D₀ A,
      originalFNGeometricFamily_choice_independent hA D₀ A, ?_⟩
    exact hreg

end LowDimensionalTopology.Geometry.Teichmuller
