/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCircleAffineLift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNConditionalHomeomorph

/-! Exact real angles and marked-class identification from continuous
original paths and explicit circle-phase geometry. Length and circle-phase
laws remain hypotheses here; their geometric construction is separate. -/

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
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
variable (D₀ : OriginalFNRealization M inc)

/-- Continuous circle-phase laws and fixed actual length coordinates
force the same chosen full real branch, with no undetermined full turns. -/
theorem originalFNRealCoordinateMap_eq_update_of_circle_path
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (x₀ : nativeFrickeImage hA) (x : C(ℝ, nativeFrickeImage hA)) (hx₀ : x 0 = x₀)
    (j : Fin (3 * g - 3)) (a : ℝ)
    (hlength : ∀ t : ℝ,
      (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ (x t)).1 =
        (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x₀).1)
    (hphase : ∀ (t : ℝ) (k : Fin (3 * g - 3)), φ (x t) k =
      if k = j then φ x₀ k * Circle.exp (a * t) else φ x₀ k) :
    ∀ t : ℝ,
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ (x t) =
        ((originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ x₀).1,
          Function.update (Θ x₀) j (Θ x₀ j + a * t)) := by
  let θ : C(ℝ, Fin (3 * g - 3) → ℝ) := Θ.comp x
  have hθ (t : ℝ) (k : Fin (3 * g - 3)) : Circle.exp (θ t k) = φ (x t) k :=
    congrFun (hΘ k) (x t)
  have hangles := continuous_real_angles_eq_update_of_circle_exp θ j a (by
    intro t k
    rw [hθ t k, hθ 0 k, hx₀]
    exact hphase t k)
  intro t
  apply Prod.ext
  · exact hlength t
  · have hh := hangles t
    change Θ (x t) = Function.update (Θ (x 0)) j (Θ (x 0) j + a * t) at hh
    rw [hx₀] at hh
    exact hh

/-- Once the explicit length and circle-phase geometry holds for an
actual continuous class path, the original coordinate homeomorphism
identifies it with every specified inverse-FN path, at the exact parameter.
No equality of the two marked classes is an input. -/
theorem originalFN_class_path_eq_inverse_of_circle_phases
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hF : IsHomeomorph (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ))
    (j : Fin (3 * g - 3)) (a : ℝ) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    ∀ (δ γ : C(ℝ, TeichmullerSpace.{0, 0} R)),
      δ 0 = TeichmullerSpace.basePoint R →
      (∀ t : ℝ, (F (nativeFrickeHomeomorph hA hAlt (δ t))).1 = (F x₀).1) →
      (∀ (t : ℝ) (k : Fin (3 * g - 3)),
        φ (nativeFrickeHomeomorph hA hAlt (δ t)) k =
          if k = j then φ x₀ k * Circle.exp (a * t) else φ x₀ k) →
      (∀ ξ : ℝ, F (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
        ((F x₀).1, Function.update (F x₀).2 j ξ)) →
      ∀ t : ℝ, δ t = γ ((F x₀).2 j + a * t) := by
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  dsimp only
  intro δ γ hδ₀ hlength hphase hγ t
  let x : C(ℝ, nativeFrickeImage hA) :=
    ⟨fun u => nativeFrickeHomeomorph hA hAlt (δ u),
      (nativeFrickeHomeomorph hA hAlt).continuous.comp δ.continuous⟩
  have hx₀ : x 0 = x₀ := congrArg (nativeFrickeHomeomorph hA hAlt) hδ₀
  have hcoords := originalFNRealCoordinateMap_eq_update_of_circle_path
    R hg hgenus hA hAlt D₀ φ Θ hΘ x₀ x hx₀ j a hlength hphase t
  apply (nativeFrickeHomeomorph hA hAlt).injective
  apply hF.injective
  exact hcoords.trans (hγ ((F x₀).2 j + a * t)).symm

end LowDimensionalTopology.Geometry.Teichmuller
