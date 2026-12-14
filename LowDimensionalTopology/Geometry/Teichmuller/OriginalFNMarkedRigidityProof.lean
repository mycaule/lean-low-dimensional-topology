/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoordinateChamberConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.NormalizedCanonicalConjugacyReverse
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNMarkedGluing

/-! The full original marked FN rigidity predicate, with its original
real-angle branch and marking homotopy. Actual peripheral bases, joining
words and every lifted adjacency supply one whole marking-group conjugacy.
Dynamic normalization and the original covering homotopy finish the proof.
No unmarked comparison, smooth approximation or adjacency certificate is
substituted for the original conclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- Equal values of the original complete real FN coordinates give an
analytic homeomorphism compatible with the original markings up to homotopy.
The registered predicate is unchanged and no new hypothesis is added. -/
theorem originalFNMarkedCoordinateRigidity_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)) :
    Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity R hg hgenus hA hAlt D₀ φ Θ := by
  intro _hU hφ hΘ m n hcoord
  let P := chosenCanonicalModel hA m
  let Q := chosenCanonicalModel hA n
  obtain ⟨ρ, hword, A, hconj⟩ := D₀.exists_marking_deck_conjugacy_of_coordinates
    R hg hgenus hA hAlt φ Θ hφ hΘ m n P Q hcoord
  exact P.equivalent_of_whole_deck_conjugacy Q ρ hword A hconj

end LowDimensionalTopology.Geometry.Teichmuller
