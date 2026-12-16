/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularTransverseTargetMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistCurve
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Maps.Proper.Basic

/-! Transverse marked length along every prescribed real twist line.
The complete period is arbitrary and the signed coordinate speed may
reverse the direction of the raw angular family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Surfaces.HandlePresentation

open AngularTwist

theorem strictConvex_proper_unique_rescale (f g : ℝ → ℝ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ t, g (a * t) = f t)
    (hc : StrictConvexOn ℝ univ f) (hp : IsProperMap f)
    (hm : ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r) :
    StrictConvexOn ℝ univ g ∧ IsProperMap g ∧ ∃! s : ℝ, ∀ r : ℝ, g s ≤ g r := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun t => a * t
      invFun := fun t => t / a
      left_inv := fun t => mul_div_cancel_left₀ t ha
      right_inv := fun t => mul_div_cancel₀ t ha
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_id.div_const _ }
  have he (x : ℝ) : g x = f (e.symm x) := by
    rw [← h]
    exact congrArg g (e.apply_symm_apply x).symm
  refine ⟨⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ hxy u v hu hv huv
    rw [he, he x, he y]
    have he' : e.symm (u • x + v • y) = u • e.symm x + v • e.symm y := by
      change (u * x + v * y) / a = u * (x / a) + v * (y / a)
      ring
    rw [he']
    exact hc.2 (mem_univ _) (mem_univ _) (e.symm.injective.ne hxy) hu hv huv
  · rw [show g = f ∘ e.symm from funext he]
    exact hp.comp e.symm.isProperMap
  · obtain ⟨t, ht, hu⟩ := hm
    refine ⟨a * t, fun r => ?_, fun r hr => ?_⟩
    · rw [h, he r]
      exact ht _
    · have hmin (w : ℝ) : f (e.symm r) ≤ f w := by rw [← he, ← h]; exact hr _
      exact (e.apply_symm_apply r).symm.trans (congrArg e (hu _ hmin))

set_option backward.isDefEq.respectTransparency false in
/-- The original statement follows for the full family of simple
transverse geodesics, with no extra assumption about their crossing count. -/
theorem originalFNTransverseTwistLengthConvexity_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ)) :
    letI := nativeFrickeTopology hA
    (∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j) →
    (∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j) →
    ∀ (t₀ : nativeFrickeImage hA) (j : Fin (3 * g - 3))
      (τ : OriginalClosedGeodesic M),
      Function.Injective (τ.periodic.lift : AddCircle (1 : ℝ) → X) →
      Set.range τ.curve ⊆
        (D₀.component ((inc.copy (j, 0)).1)).val ∪
          Set.range (D₀.cuff j).curve ∪
            (D₀.component ((inc.copy (j, 1)).1)).val →
      Set.range τ.curve ≠ Set.range (D₀.cuff j).curve →
      (Set.range τ.curve ∩ Set.range (D₀.cuff j).curve).Nonempty →
      ∀ γ : C(ℝ, TeichmullerSpace.{0, 0} R),
        (∀ s : ℝ,
          originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
            (nativeFrickeHomeomorph hA (γ s)) =
              ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).1,
                Function.update
                  (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j
                  ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j + s))) →
        let f : ℝ → ℝ := fun s =>
          frickeGeodesicLength R hg hgenus hA τ.toLoop
            (nativeFrickeHomeomorph hA (γ s))
        StrictConvexOn ℝ Set.univ f ∧ IsProperMap f ∧
          ∃! s : ℝ, ∀ r : ℝ, f s ≤ f r := by
  classical
  let := nativeFrickeTopology hA
  intro hφ hΘ x j τ hτ _hsupport hne hinter γ hγ
  let H := nativeFrickeHomeomorph hA
  let F := originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
  let L := frickeGeodesicLength R hg hgenus hA τ.toLoop
  obtain ⟨m, hm⟩ := Quotient.exists_rep (H.symm x)
  change TeichmullerSpace.mk m = H.symm x at hm
  have hx : H (TeichmullerSpace.mk m) = x := by rw [hm, H.apply_symm_apply]
  let N := (chosenCanonicalModel hA m).model
  obtain ⟨⟨D₁, t₀₁⟩⟩ := D₀.exists_marked_realization hg hgenus m N
  obtain ⟨a, ha, δ, _, hcoords, hc, hp, hmin⟩ :=
    OriginalFNRealization.exists_angular_coordinate_path_transverse_minimum
      R hg hgenus hA D₀ φ Θ hφ hΘ τ hτ j hne hinter m D₁ t₀₁
  refine strictConvex_proper_unique_rescale (fun t => L (H (δ t))) (fun t => L (H (γ t)))
    a ha ?_ hc hp hmin
  intro t
  apply congrArg L
  apply (originalFNRealCoordinateMap_isHomeomorph R hg hgenus hA D₀
    φ Θ hφ hΘ).injective
  have he : F (H (δ t)) =
      ((F (H (TeichmullerSpace.mk m))).1, Function.update (F (H (TeichmullerSpace.mk m))).2 j
        ((F (H (TeichmullerSpace.mk m))).2 j + a * t)) := hcoords t
  rw [hx] at he
  exact (hγ _).trans he.symm

end LowDimensionalTopology.Geometry.Teichmuller
