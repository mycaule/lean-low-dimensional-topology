/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealizationFromLengths
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealCoordinatesOpenEmbedding

/-! Complete continuous angular translations on the actual native image.
No arbitrary length gluing realization is assumed. -/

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


/-- The actual native marked class obtained by adding an arbitrary full
real vector to its original twist coordinates, preserving every length. -/
def originalFNRealAngleAction (x : nativeFrickeImage hA) (v : Fin (3 * g - 3) → ℝ) :
    nativeFrickeImage hA :=
  Classical.choose (AngularTwist.OriginalFNRealization.exists_full_real_angles_at_fixed_lengths
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x
      ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).2 + v))

/-- The action keeps the full length vector and adds exactly the given
real-angle vector, in the same continuous branch. -/
theorem originalFNRealAngleAction_coordinates (x : nativeFrickeImage hA)
    (v : Fin (3 * g - 3) → ℝ) :
    originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
      (originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v) =
      ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).1,
        (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).2 + v) :=
  Classical.choose_spec
    (AngularTwist.OriginalFNRealization.exists_full_real_angles_at_fixed_lengths
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).2 + v))

/-- Joint continuity follows from the proved embedding of the original
FN map, without arbitrary positive-length realization. -/
theorem continuous_originalFNRealAngleAction :
    Continuous (fun p : nativeFrickeImage hA × (Fin (3 * g - 3) → ℝ) =>
      originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ p.1 p.2) := by
  have hf := originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  apply hf.isInducing.continuous_iff.mpr
  have hc := (hf.continuous.comp continuous_fst).fst.prodMk
    ((hf.continuous.comp continuous_fst).snd.add continuous_snd)
  exact hc.congr fun p =>
    (originalFNRealAngleAction_coordinates R hg hgenus hA hAlt D₀ φ Θ hφ hΘ p.1 p.2).symm

/-- Zero twisting fixes the actual marked class. -/
theorem originalFNRealAngleAction_zero (x : nativeFrickeImage hA) :
    originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x 0 = x := by
  apply (originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).injective
  rw [originalFNRealAngleAction_coordinates]
  simp only [add_zero, Prod.eta]

/-- Successive full-angle changes add on actual marked classes. -/
theorem originalFNRealAngleAction_add (x : nativeFrickeImage hA)
    (v w : Fin (3 * g - 3) → ℝ) :
    originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
      (originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v) w =
      originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x (v + w) := by
  apply (originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).injective
  simp only [originalFNRealAngleAction_coordinates, add_assoc]

/-- Every real angular translation is a genuine homeomorphism of the
whole original native marked space, with inverse the opposite translation. -/
def originalFNRealAngleHomeomorph (v : Fin (3 * g - 3) → ℝ) :
    nativeFrickeImage hA ≃ₜ nativeFrickeImage hA where
  toFun x := originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v
  invFun x := originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x (-v)
  left_inv x := by
    dsimp only
    rw [originalFNRealAngleAction_add, add_neg_cancel, originalFNRealAngleAction_zero]
  right_inv x := by
    dsimp only
    rw [originalFNRealAngleAction_add, neg_add_cancel, originalFNRealAngleAction_zero]
  continuous_toFun := (continuous_originalFNRealAngleAction
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).comp (continuous_id.prodMk continuous_const)
  continuous_invFun := (continuous_originalFNRealAngleAction
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).comp (continuous_id.prodMk continuous_const)

/-- The angular action is free: equality of actual marked classes forces
the complete real translation vector to vanish. -/
theorem originalFNRealAngleAction_eq_self_iff (x : nativeFrickeImage hA)
    (v : Fin (3 * g - 3) → ℝ) :
    originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v = x ↔ v = 0 := by
  constructor
  · intro h
    have hc := originalFNRealAngleAction_coordinates R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v
    rw [h] at hc
    have hv := (congrArg Prod.snd hc).symm
    exact add_left_cancel (hv.trans (add_zero _).symm)
  · rintro rfl
    exact originalFNRealAngleAction_zero R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x

/-- The angular orbits are exactly the fibers of the full original length
vector. This uses equality of actual marked classes, not just phases. -/
theorem originalFNRealAngleAction_orbit_iff (x y : nativeFrickeImage hA) :
    (∃ v : Fin (3 * g - 3) → ℝ,
      originalFNRealAngleAction R hg hgenus hA hAlt D₀ φ Θ hφ hΘ x v = y) ↔
      (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x).1 =
        (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ y).1 := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [originalFNRealAngleAction_coordinates]
  · intro hlen
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    refine ⟨(F y).2 - (F x).2, ?_⟩
    apply (originalFNRealCoordinateMap_isOpenEmbedding R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).injective
    rw [originalFNRealAngleAction_coordinates]
    change ((F x).1, (F x).2 + ((F y).2 - (F x).2)) = F y
    rw [← add_sub_assoc, add_sub_cancel_left]
    exact Prod.ext hlen rfl

/-- Translate full real twists on the original Teichmuller quotient with
its original native Fricke topology. Both the action and its inverse are
transported through the proved native coordinate homeomorphism. -/
def originalFNMarkedRealAngleHomeomorph (v : Fin (3 * g - 3) → ℝ) :
    letI := nativeFrickeTopology hA
    TeichmullerSpace.{0, 0} R ≃ₜ TeichmullerSpace.{0, 0} R := by
  letI := nativeFrickeTopology hA
  exact (nativeFrickeHomeomorph hA hAlt).trans
    ((originalFNRealAngleHomeomorph R hg hgenus hA hAlt D₀ φ Θ hφ hΘ v).trans
      (nativeFrickeHomeomorph hA hAlt).symm)

end LowDimensionalTopology.Geometry.Teichmuller
