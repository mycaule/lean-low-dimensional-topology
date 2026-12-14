/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealizationFromLengths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealCoordinatesOpenEmbedding

/-! The actual native marked space is the product of its realized
positive-length domain and all full real angles. The realized length domain
is open; equality with the entire positive cone is not assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)
variable (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
variable (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
variable (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
  (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
  (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
  (j : Fin (3 * g - 3)),
  φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
    ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
variable (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)



include hφ hΘ in
/-- The actual realized full-length domain is open in the positive cone.
This is not a surjectivity assertion for arbitrary positive lengths. -/
theorem originalFNRealLengthImage_isOpen :
    IsOpen (Prod.fst '' Set.range
      (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ)) :=
  isOpenMap_fst _
    (originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).isOpen_range

/-- Full FN coordinates identify the whole actual native marked space
with its actual realized length domain times ALL real angles. -/
def originalFNLengthAngleHomeomorph :
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    nativeFrickeImage hA ≃ₜ (Prod.fst '' Set.range F) × (Fin (3 * g - 3) → ℝ) := by
  dsimp only
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  have hf := originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  have hr := originalFNRealCoordinateMap_range_eq_length_range_prod R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  exact hf.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans
    ((Homeomorph.Set.prod (Prod.fst '' Set.range F) Set.univ).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))))

/-- The product homeomorphism retains the literal original length and
real-angle coordinates; it is not an unrelated Euclidean parametrization. -/
theorem originalFNLengthAngleHomeomorph_coordinates (x : nativeFrickeImage hA) :
    ((originalFNLengthAngleHomeomorph R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x).1.val,
      (originalFNLengthAngleHomeomorph R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x).2) =
        originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x := rfl

/-- The zero-angle representative of each actually realized full-length
vector varies continuously, without assuming existence at other lengths. -/
def originalFNZeroAngleSection :
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    C((Prod.fst '' Set.range F), nativeFrickeImage hA) := by
  dsimp only
  let H := originalFNLengthAngleHomeomorph R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  exact ⟨fun L => H.symm (L, 0), H.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The section realizes its given actual length vector and exactly the
zero vector in the same chosen original real branch. -/
theorem originalFNZeroAngleSection_coordinates
    (L : Prod.fst '' Set.range (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ)) :
    originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
      (originalFNZeroAngleSection R hg hgenus hA hAlt D₀ φ Θ hφ hΘ L) = (L.val, 0) := by
  let H := originalFNLengthAngleHomeomorph R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  have h := congrArg (fun p :
      (Prod.fst '' Set.range (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ)) ×
        (Fin (3 * g - 3) → ℝ) => (p.1.val, p.2)) (H.apply_symm_apply (L, 0))
  exact h

end LowDimensionalTopology.Geometry.Teichmuller
