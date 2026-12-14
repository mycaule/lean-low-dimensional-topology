/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealCoordinates
public import Mathlib.Topology.Separation.Hausdorff

/-! A nonconstant affine real angular coordinate supplies an explicit
continuous left inverse to its actual parameter path. The path is a closed
embedding in the original native Fricke topology, independently of any
surjectivity or global rigidity of the full FN coordinate map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- The actual continuous affine-coordinate left inverse. -/
def affineRealCoordinateRetraction {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, ℝ)) (b a : ℝ) : C(Z, ℝ) :=
  ⟨fun z => (f z - b) / a, (f.continuous.sub continuous_const).div_const a⟩

/-- A nonzero affine slope recovers the original whole real parameter. -/
theorem affineRealCoordinateRetraction_leftInverse
    {Z : Type*} [TopologicalSpace Z] (f : C(Z, ℝ)) (b a : ℝ) (ha : a ≠ 0)
    (δ : ℝ → Z) (hclock : ∀ t, f (δ t) = b + a * t) :
    Function.LeftInverse (affineRealCoordinateRetraction f b a) δ := by
  intro t
  change (f (δ t) - b) / a = t
  rw [hclock, add_sub_cancel_left, mul_div_cancel_left₀ _ ha]

/-- A continuous path with a continuous nonconstant affine real coordinate
is an embedding, with the displayed actual continuous left inverse. -/
theorem isEmbedding_of_affine_real_coordinate
    {Z : Type*} [TopologicalSpace Z] (f : C(Z, ℝ)) (b a : ℝ) (ha : a ≠ 0)
    (δ : C(ℝ, Z)) (hclock : ∀ t, f (δ t) = b + a * t) :
    IsEmbedding δ :=
  (affineRealCoordinateRetraction_leftInverse f b a ha δ hclock).isEmbedding
    (affineRealCoordinateRetraction f b a).continuous δ.continuous

/-- In a Hausdorff target, the same real coordinate makes the entire
parameter line closed, in addition to supplying a topological embedding. -/
theorem isClosedEmbedding_of_affine_real_coordinate
    {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (f : C(Z, ℝ)) (b a : ℝ) (ha : a ≠ 0)
    (δ : C(ℝ, Z)) (hclock : ∀ t, f (δ t) = b + a * t) :
    IsClosedEmbedding δ :=
  (affineRealCoordinateRetraction_leftInverse f b a ha δ hclock).isClosedEmbedding
    (affineRealCoordinateRetraction f b a).continuous δ.continuous

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
  {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- The actual j-th angular coordinate recovers the real parameter on
the native Teichmuller space. Only the supplied continuous branch is used. -/
def originalFNAngularRetraction
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (j : Fin (3 * g - 3)) (b a : ℝ) :
    let := nativeFrickeTopology hA
    C(TeichmullerSpace.{0, 0} R, ℝ) := by
  let := nativeFrickeTopology hA
  let f : C(TeichmullerSpace.{0, 0} R, ℝ) :=
    ⟨fun x => Θ (nativeFrickeHomeomorph hA hAlt x) j,
      (continuous_apply j).comp (Θ.continuous.comp (nativeFrickeHomeomorph hA hAlt).continuous)⟩
  exact affineRealCoordinateRetraction f b a

/-- A genuine native class path with an affine j-th real angle has its
explicit continuous left inverse and is a closed embedding. Hausdorffness
comes from the proved finite Fricke embedding, without full FN rigidity. -/
theorem originalFN_angular_path_leftInverse_and_isClosedEmbedding
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (j : Fin (3 * g - 3)) (b a : ℝ) (ha : a ≠ 0) :
    let := nativeFrickeTopology hA
    ∀ δ : C(ℝ, TeichmullerSpace.{0, 0} R),
      (∀ t, Θ (nativeFrickeHomeomorph hA hAlt (δ t)) j = b + a * t) →
      Function.LeftInverse (originalFNAngularRetraction hA hAlt Θ j b a) δ ∧ IsClosedEmbedding δ := by
  let := nativeFrickeTopology hA
  let : T2Space (TeichmullerSpace.{0, 0} R) := (nativeFricke_isEmbedding hA hAlt).t2Space
  dsimp only
  intro δ hclock
  have hi : Function.LeftInverse (originalFNAngularRetraction hA hAlt Θ j b a) δ := by
    intro t
    change (Θ (nativeFrickeHomeomorph hA hAlt (δ t)) j - b) / a = t
    rw [hclock, add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
  exact ⟨hi, hi.isClosedEmbedding (originalFNAngularRetraction hA hAlt Θ j b a).continuous δ.continuous⟩

/-- The original length-angle formula along an actual native path already
implies a closed embedding. No inverse, injectivity, gluing or surjectivity
of the complete FN map is assumed. -/
theorem originalFN_coordinate_path_leftInverse_and_isClosedEmbedding
    (hgenus : R.HasGenus g) {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (lengths : Fin (3 * g - 3) → Ioi (0 : ℝ)) (angles : Fin (3 * g - 3) → ℝ)
    (j : Fin (3 * g - 3)) (a : ℝ) (ha : a ≠ 0) :
    let := nativeFrickeTopology hA
    ∀ δ : C(ℝ, TeichmullerSpace.{0, 0} R),
      (∀ t, originalFNRealCoordinateMap R hg hgenus hA hAlt D Θ
        (nativeFrickeHomeomorph hA hAlt (δ t)) =
          (lengths, Function.update angles j (angles j + a * t))) →
      Function.LeftInverse (originalFNAngularRetraction hA hAlt Θ j (angles j) a) δ ∧
        IsClosedEmbedding δ := by
  let := nativeFrickeTopology hA
  dsimp only
  intro δ hcoords
  apply originalFN_angular_path_leftInverse_and_isClosedEmbedding hA hAlt Θ j (angles j) a ha δ
  intro t
  have he := congrArg (fun p => p.2 j) (hcoords t)
  simpa only [originalFNRealCoordinateMap, Function.update_self] using he

end LowDimensionalTopology.Geometry.Teichmuller
