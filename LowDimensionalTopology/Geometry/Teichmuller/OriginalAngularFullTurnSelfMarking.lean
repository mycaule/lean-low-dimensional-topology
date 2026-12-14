/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullTurnMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularConstructedCoordinatePath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularFullPeriodParameter
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarDescent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsBoundaryStrip

/-! Full-period motion of one actual cuff as a positive smooth self
marking, with its signed lift on every original angle coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

open Surfaces.HandlePresentation TeichmullerSpace

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "H" => nativeFrickeHomeomorph hA hAlt

include hgenus hφ hΘ in
set_option backward.isDefEq.respectTransparency false in
/-- The sign is selected by the actual left seam germ. Its size is fixed
by the full-period length of the original closed geodesic. -/
theorem originalFN_smooth_marking_turn_coordinates
    (j : Fin (3*g-3))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D₀.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (C : X ≃ₜ X)
    (hcollar : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (LiZhongQC.adjustProjection M.halfPlaneCover Q z) =
        LiZhongQC.adjustProjection M.halfPlaneCover Q
          (elementaryMap (canonicalBandWidth s hs) (-(2 * s)) z))
    (hoff : ∀ x, x ∉ LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s →
      C x = x) :
    ∃ (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
      (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass f.toHomeomorph)
        (ContinuousMap.ofClass C.symm) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ k, Θ (H (TeichmullerSpace.mk (originalFNSelfMarkedSurface R f hf))) k =
          Θ (H (basePoint R)) k + (if k = j then ε * (2 * Real.pi) else 0) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  obtain ⟨b, _, δ, μ, _, _, _, _, _, hclass, hcoeff, hcoord⟩ :=
    OriginalFNRealization.exists_constructed_angular_coordinate_path
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ hp j A Q s hs hAΓ hcov hQA
  obtain ⟨f, hf, hhom, hmark⟩ := originalCuff_full_turn_smooth_marking R hg hgenus
    (D₀.cuff j) (D₀.simple j) hp A Q s hs hAΓ hcov hQA C hcollar hoff
    (δ (2 * s)) (μ (2 * s)) (hclass _) (hcoeff _)
  refine ⟨f, hf, hhom, (if b = 0 then 1 else -1), by split <;> simp, ?_⟩
  intro k
  rw [hmark]
  have hl := originalCuff_full_length_eq_twice_log_parameter
    (R := R) (D₀.cuff j) hp A Q s hs hAΓ hcov hQA
  have hk := congrFun (congrArg Prod.snd (hcoord (2 * s))) k
  dsimp only at hk
  rw [Function.update_apply, hl, mul_assoc _ (2 * Real.pi / _) _,
    div_mul_cancel₀ _ (show 2 * s ≠ 0 by positivity)] at hk
  by_cases h : k = j
  · subst k
    simp only [ite_true] at hk ⊢
    exact hk
  · simp only [h, ite_false, add_zero] at hk ⊢
    exact hk

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
