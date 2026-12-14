/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCoordinatePieceComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffBoundaryCompatibility
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticPantsGluing

/-! Equal prescribed original real coordinates yield a genuine analytic
homeomorphism between the original target surfaces. The original marked
homotopy clause remains a separate obligation; this result does not assert
marked FN rigidity. No pants, boundary matching or global comparison data
are additional hypotheses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- The geometric comparison in the original coordinate-rigidity input is
constructed on the actual target carriers. This theorem deliberately makes
no claim about the still separate marking homotopy. -/
theorem OriginalFNRealization.exists_analytic_homeomorph_of_real_coordinates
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
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩) :
    ∃ k : m.carrier ≃ₜ n.carrier,
      RiemannAnalyticMap m.surface.toRiemannAtlas n.surface.toRiemannAtlas k := by
  obtain ⟨D, E, tD, tE, F, hF, hK, _hclosed, hlabel, _hiso⟩ :=
    D₀.exists_piecewise_analytic_comparisons_of_real_coordinates R hg hgenus hA hAlt Θ m n hcoord
  have hmatch := D₀.copyCuffTraceComparisons_eq_of_real_coordinates R hg hgenus hA hAlt
    φ Θ hφ hΘ m n (chosenCanonicalModel hA m).model (chosenCanonicalModel hA n).model
    D E tD tE F hF hK hlabel hcoord
  obtain ⟨k, hk, _hsquare, _hcomponents, _hcuffs⟩ :=
    D.exists_analytic_homeomorph_of_matched_pants E F hF hK hlabel hmatch
  exact ⟨k, hk⟩

/-- The same original coordinate input also produces one positive SL
comparison of the two specified canonical covers and the full original
hyperbolic distance equality. No marking-conjugacy assertion is added. -/
theorem OriginalFNRealization.exists_native_isometry_of_real_coordinates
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
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩) :
    let N := (chosenCanonicalModel hA m).model
    let P := (chosenCanonicalModel hA n).model
    ∃ (k : m.carrier ≃ₜ n.carrier) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      RiemannAnalyticMap m.surface.toRiemannAtlas n.surface.toRiemannAtlas k ∧
      (∀ z, P.halfPlaneCover (A • z) = k (N.halfPlaneCover z)) ∧
      ∀ x y, P.distance (k x) (k y) = N.distance x y := by
  obtain ⟨D, E, tD, tE, F, hF, hK, _hclosed, hlabel, _hiso⟩ :=
    D₀.exists_piecewise_analytic_comparisons_of_real_coordinates R hg hgenus hA hAlt Θ m n hcoord
  have hmatch := D₀.copyCuffTraceComparisons_eq_of_real_coordinates R hg hgenus hA hAlt
    φ Θ hφ hΘ m n (chosenCanonicalModel hA m).model (chosenCanonicalModel hA n).model
    D E tD tE F hF hK hlabel hcoord
  obtain ⟨k, A, hk, hcover, hdist, _hsquare, _hcomponents, _hcuffs⟩ :=
    D.exists_native_isometry_of_matched_pants E F hF hK hlabel hmatch
  exact ⟨k, A, hk, hcover, hdist⟩

end LowDimensionalTopology.Geometry.Teichmuller
