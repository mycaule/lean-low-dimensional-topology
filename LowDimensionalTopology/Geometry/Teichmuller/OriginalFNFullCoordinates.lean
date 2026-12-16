/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedGluing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedLengthsOfAnalyticSeams
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedMarkedRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealCoordinatesOpenEmbedding
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProvedRealCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistCurve

/-! Arbitrary full Fenchel–Nielsen coordinates on the original closed surface.
The marked realization uses the actual common quotient and the prescribed
full cuff lengths. The angular deformation carries the entire real lifts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))

variable (D₀ : OriginalFNRealization M inc)

/-- The original length and real twist-angle map is a homeomorphism onto
the full positive-length and real-angle product for every admissible lift. -/
theorem originalFNRealCoordinateMap_isHomeomorph_proved
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) :
    IsHomeomorph (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ) :=
  originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA D₀
    φ Θ hφ hΘ

/-- The book's one-coordinate deformation inside the original marked space
with the entire real line as parameter and all other coordinates fixed. -/
theorem exists_originalFNTwistCurve_proved
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (lengths : Fin (3 * g - 3) → Set.Ioi (0 : ℝ))
    (angles : Fin (3 * g - 3) → ℝ) (j : Fin (3 * g - 3)) :
    letI := nativeFrickeTopology hA
    ∃ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
      ∀ ξ : ℝ,
        originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
          (nativeFrickeHomeomorph hA (γ ξ)) =
            (lengths, Function.update angles j ξ) :=
  exists_originalFNTwistCurve R hg hgenus hA D₀
    φ Θ hφ hΘ
    lengths angles j

end LowDimensionalTopology.Geometry.Teichmuller
