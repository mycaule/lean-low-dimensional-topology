/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalNormalizedModelTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-! The polygon marking and its normalized models on any chosen target.
The same original oriented cut is read through its smooth marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)

include hA in
/-- Keep the very same matrices and base lift on the new reference.
The original marking cancels in the polygon map at its identity point. -/
theorem canonicalNormalizedModelsAvailable_at_marked_reference
    (m : MarkedRiemannSurface.{0, 0} R) :
    Unproved.Teichmuller.CanonicalNormalizedModelsAvailable m.surface hg
      (m.marking.toHomeomorph.symm.trans e) := by
  apply (canonicalNormalizedModelsAvailable_iff_reference _ _ _).mpr
  obtain ⟨P⟩ := hA m
  exact ⟨{ model := P.model
           liftBase := P.liftBase
           liftBase_proj := P.liftBase_proj
           matrices := P.matrices
           represents := P.represents
           alpha_attracting := P.alpha_attracting
           beta_attracting_repelling := P.beta_attracting_repelling }⟩

/-- An admissible full real branch at any reference, normalized at its
identity. The angular values refer to all actual marked realizations. -/
theorem exists_originalFN_normalized_branch
    (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc) :
    ∃ (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
      (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)),
      (∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
        (j : Fin (3 * g - 3)),
        φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j) ∧
      (∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j) ∧
      let t := Set.rangeFactorization (finiteFrickeCoordinates hA) (TeichmullerSpace.basePoint R)
      ∀ j, Θ t j = Complex.arg (φ t j) := by
  let hAlt := fun m => (chosenCanonicalModel hA m).canonicalLastPairAxisAlternation
  obtain ⟨φ, Θ, hzero, hΘ, _, hval⟩ := exists_originalFNAnalyticRealCoordinates_from_reference
    R hg hgenus hA hAlt D₀
      (Set.rangeFactorization (finiteFrickeCoordinates hA) (TeichmullerSpace.basePoint R))
  refine ⟨φ, Θ, ?_, hΘ, hzero⟩
  intro m N D t j
  exact (congrFun (hΘ j) _).symm.trans (hval m N D t j).2

end LowDimensionalTopology.Geometry.Teichmuller
