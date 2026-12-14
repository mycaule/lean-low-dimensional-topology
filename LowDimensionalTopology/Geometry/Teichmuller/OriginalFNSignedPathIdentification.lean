/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularArbitraryTargetPath
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNUnitNativeTwist
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceChangePhase
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProvedRealCoordinates

/-! Identify the actual marked angular deformation with the inverse-coordinate
unit curve at any marked surface. Its cover, normalizer and coefficient family
are fixed before the path is constructed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)

variable
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D₁ : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D₁)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m,rfl⟩⟩ j = D₁.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)

open AngularTwist

local notation "H" => sameOriginalFNPointwiseEquiv R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize

local notation "σ" => sameOriginalFNUnitCurve R hg hgenus hA hAlt D₀
  hU φ Θ hφ hΘ hRigid hRealize

set_option backward.isDefEq.respectTransparency false in
/-- Identify the entire marked path, including its parametrization, on the
same target. Only a homotopy to the specified QC change of marking is needed. -/
theorem sameOriginalFN_unitCurve_prescribed_markings
    (m : MarkedRiemannSurface.{0, 0} R)
    (hS : m.surface.HasGenus g)
    (f : X ≃ₜ m.carrier)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := m.surface.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsQCRS f)
    (hmark : ContinuousMap.Homotopic m.markingMap (ContinuousMap.ofClass f))
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    (D : OriginalFNRealization N inc) (hD : OriginalFNMarkedTransport D₀ m D)
    {Γ : Subgroup Deck}
    (hp : let := m.surface.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ N.halfPlaneCover)
    (j : Fin (3 * g - 3)) (b : Fin 2) (hb : OriginalFNCopyLeftGerm D j b)
    (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers N.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : Hyperbolic.realSLMobius (Q * A * Q⁻¹) =
      Hyperbolic.realSLMobius (Fuchsian.hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let := m.surface.toRiemannAtlas.toChartedSpace
    let Δ := Γ.map (MulAut.conj Q).toMonoidHom
    ∃ μ : ℝ → LiZhongQC.MarkedRS m.carrier,
      (∀ t, Quot.mk (LiZhongQC.MarkedRS.Equiv (S₀ := m.carrier)) (μ t) =
        toSource m.surface (referenceChangeEquiv R m.surface hg hgenus hS f hf
          (σ (mk m) j b t))) ∧
      ∀ t, LiZhongQC.s27u_liftCoeff (LiZhongQC.adjustProjection N.halfPlaneCover Q)
          (μ t).marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
        rightCosetCoefficientSum (canonicalBandWidth s hs) Δ s t := by
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := nativeFrickeTopology hA
  obtain ⟨c, hc, δ, μ, _, hcoord, hclass, hcoeff⟩ :=
    OriginalFNRealization.exists_prescribed_angular_path_at_target R hg hgenus hA hAlt
      D₀ φ Θ hφ hΘ m D hD hp j A Q s hs hAΓ hcov hQA
  have hcb := (D.existsUnique_copyLeftGerm j).unique hc hb
  subst c
  have hlength : ((H (mk m)).1 j : ℝ) = (D.cuff j).length.toReal :=
    ((originalFNRealCoordinateMap_analytic_and_coordinates_from_reference
      R hg hgenus hA hAlt D₀ φ Θ hφ hΘ).2 m N D hD j).1
  refine ⟨μ, ?_, hcoeff⟩
  intro t
  have hδ : σ (mk m) j b t = δ t := by
    rw [sameOriginalFNUnitCurve, hlength, Equiv.symm_apply_eq]
    exact (hcoord t).symm
  obtain ⟨n, hn, he⟩ := hclass t
  rw [hδ, ← hn, originalFN_referenceChange_composed_marking R hg hgenus m hS f hf hmark n]
  exact he.symm

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
