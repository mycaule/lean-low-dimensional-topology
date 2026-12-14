/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClassPathIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProvedRealCoordinates

/-! Actual target pants data supply the length and circle-phase inputs
for the exact real-angle and marked-class conclusion. Their geometric
length and phase laws are explicit hypotheses, not certificate fields. -/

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

/-- Actual transported target realizations with the stated full BV
lengths and circle phases determine the prescribed inverse-FN marked
class, including the exact continuous real branch at every real parameter.
The geometric target length/phase laws remain explicit. -/
theorem originalFN_class_path_eq_inverse_of_target_pants
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (k : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ k = D.phase k)
    (hΘ : ∀ k, Circle.exp ∘ (fun x => Θ x k) = fun x => φ x k)
    (hF : IsHomeomorph (originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ))
    (j : Fin (3 * g - 3)) (a : ℝ) :
    let := nativeFrickeTopology hA
    let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
    let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
    ∀ (δ γ : C(ℝ, TeichmullerSpace.{0, 0} R)),
      δ 0 = TeichmullerSpace.basePoint R →
      ∀ (m : ℝ → MarkedRiemannSurface.{0, 0} R)
        (N : ∀ t, HyperbolicSurfaceModel (m t).surface.toRiemannSurface)
        (D : ∀ t, OriginalFNRealization (N t) inc)
        (_transport : ∀ t, OriginalFNMarkedTransport D₀ (m t) (D t)),
        (∀ t, TeichmullerSpace.mk (m t) = δ t) →
        (∀ (t : ℝ) (k : Fin (3 * g - 3)), ((D t).cuff k).length = (D₀.cuff k).length) →
        (∀ (t : ℝ) (k : Fin (3 * g - 3)), (D t).phase k =
          if k = j then D₀.phase k * Circle.exp (a * t) else D₀.phase k) →
        (∀ ξ : ℝ, F (nativeFrickeHomeomorph hA hAlt (γ ξ)) =
          ((F x₀).1, Function.update (F x₀).2 j ξ)) →
        ∀ t : ℝ, δ t = γ ((F x₀).2 j + a * t) := by
  let := nativeFrickeTopology hA
  let F := originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
  let x₀ := nativeFrickeHomeomorph hA hAlt (TeichmullerSpace.basePoint R)
  dsimp only
  intro δ γ hδ₀ m N D transport hm hlength hphase hγ
  have hcoordinates := originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
    R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  have hx (t : ℝ) : nativeFrickeHomeomorph hA hAlt (δ t) =
      ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk (m t)),
        ⟨TeichmullerSpace.mk (m t), rfl⟩⟩ :=
    Subtype.ext (congrArg (finiteFrickeCoordinates hA) (hm t).symm)
  have hlen (t : ℝ) (k : Fin (3 * g - 3)) :
      ((F (nativeFrickeHomeomorph hA hAlt (δ t))).1 k : ℝ) = ((D t).cuff k).length.toReal := by
    rw [hx t]
    exact (hcoordinates.2 (m t) (N t) (D t) (transport t) k).1
  have hph (t : ℝ) (k : Fin (3 * g - 3)) :
      φ (nativeFrickeHomeomorph hA hAlt (δ t)) k = (D t).phase k := by
    rw [hx t]
    exact hφ (m t) (N t) (D t) (transport t) k
  have hbaseLen (k : Fin (3 * g - 3)) : ((F x₀).1 k : ℝ) = (D₀.cuff k).length.toReal := by
    have hh := hlen 0 k
    rw [hδ₀] at hh
    exact hh.trans (congrArg ENNReal.toReal (hlength 0 k))
  have hbasePhase (k : Fin (3 * g - 3)) : φ x₀ k = D₀.phase k := by
    have hh := hph 0 k
    rw [hδ₀] at hh
    have hp₀ := hphase 0 k
    simp only [mul_zero, Circle.exp_zero, mul_one, ite_self] at hp₀
    exact hh.trans hp₀
  apply originalFN_class_path_eq_inverse_of_circle_phases
    R hg hgenus hA hAlt D₀ φ Θ hΘ hF j a δ γ hδ₀
  · intro t
    funext k
    apply Subtype.ext
    exact (hlen t k).trans ((congrArg ENNReal.toReal (hlength t k)).trans (hbaseLen k).symm)
  · intro t k
    rw [hph t k, hbasePhase k]
    exact hphase t k
  · exact hγ

end LowDimensionalTopology.Geometry.Teichmuller
