/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeBersRealAnalyticCompatibilityProof
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Forward regularity of the literal original FN map in the actual native
Bers chart. This uses the proved forward Fricke/Bers compatibility and the
same original continuous real twist branch. No FN local inverse, coordinate
rigidity, or marked gluing realization is assumed or used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0,0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (hU : Unproved.Teichmuller.OriginalFNTwistPhaseAnalytic R hg hgenus hA hAlt D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "F" => (Fin (3*g-3) → ℝ) × (Fin (3*g-3) → ℝ)
local notation "RI" => 𝓘(ℝ, E)
local notation "FI" => 𝓘(ℝ, F)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "K" => FN ∘ OpenPartialHomeomorph.symm c

private def originalFNForwardRescale (v : F) : F :=
  (v.1, fun j => v.1 j / (2 * Real.pi) * v.2 j)

private theorem originalFNForwardRescale_contDiff :
    ContDiff ℝ ω (originalFNForwardRescale (g := g)) := by
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr
  intro j
  have hfirst : ContDiff ℝ ω (fun v : F => v.1 j) := contDiff_pi.mp contDiff_fst j
  have hsecond : ContDiff ℝ ω (fun v : F => v.2 j) := contDiff_pi.mp contDiff_snd j
  have hscale : ContDiff ℝ ω (fun _ : F => (2 * Real.pi)⁻¹) := contDiff_const
  simpa only [div_eq_mul_inv] using (hfirst.mul hscale).mul hsecond

include hU φ hφ hΘ in
/-- The literal native FN map is real analytic in the original native atlas,
using the proved forward Fricke/Bers theorem and the unchanged real branch. -/
theorem sameOriginalFN_native_forward_contMDiff :
    let := C
    ContMDiff RI FI ω FN := by
  let := C
  let : IsManifold RI ω T := Topology.IsOpenEmbedding.isManifold_singleton
    (I := RI) (n := ω) (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
  change ContMDiff RI FI ω FN
  let Fraw := originalFNRealCoordinateZeroExtension R hg hgenus hA hAlt D₀ Θ
  have hFraw : AnalyticOnNhd ℝ Fraw (nativeFrickeImage hA) :=
    (originalFNRealCoordinateMap_analytic_and_coordinates R hg hgenus hA hAlt D₀
      hU φ Θ hφ hΘ).1
  have hFC : ContMDiff RI 𝓘(ℝ, Fin (6*g-6) → ℝ) ω (finiteFrickeCoordinates hA) :=
    nativeFrickeBersRealAnalyticCompatibility R hg hgenus hΓ hfree hp hsmooth hA
  have hvalue (q : T) :
      FN q = originalFNForwardRescale (Fraw (finiteFrickeCoordinates hA q)) := by
    rw [originalFNNativeRescaledCoordinateMap_eq_original R hg hgenus hA hAlt D₀ Θ q]
    simp only [Fraw, originalFNRealCoordinateZeroExtension,
      dite_eq_left (show finiteFrickeCoordinates hA q ∈ nativeFrickeImage hA from ⟨q, rfl⟩),
      originalFNForwardRescale]
    rfl
  intro q
  have hraw : ContMDiffAt RI FI ω (Fraw ∘ finiteFrickeCoordinates hA) q :=
    (hFraw (finiteFrickeCoordinates hA q) ⟨q, rfl⟩).contDiffAt.comp_contMDiffAt (hFC q)
  have hrescaled : ContMDiffAt RI FI ω
      (originalFNForwardRescale ∘ Fraw ∘ finiteFrickeCoordinates hA) q :=
    originalFNForwardRescale_contDiff.comp_contMDiffAt hraw
  apply hrescaled.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall hvalue

include hU φ hφ hΘ in
/-- On the whole actual Bers chart target, the same forward coordinate
expression is analytic. No local inverse of the FN map is an input. -/
theorem sameOriginalFN_native_chart_analyticOnNhd :
    AnalyticOnNhd ℝ K (c).target := by
  let := C
  let : IsManifold RI ω T := Topology.IsOpenEmbedding.isManifold_singleton
    (I := RI) (n := ω) (canonicalBersCoordinates_isOpenEmbedding R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
  have hFN : ContMDiff RI FI ω FN :=
    sameOriginalFN_native_forward_contMDiff R hp hg hgenus hΓ hfree hsmooth
      hA hAlt D₀ hU φ Θ hφ hΘ
  have hchart : ContMDiffOn RI RI ω (c).symm (c).target :=
    contMDiffOn_chart_symm (I := RI) (n := ω)
  have hK : ContDiffOn ℝ ω K (c).target :=
    (hFN.comp_contMDiffOn hchart).contDiffOn
  intro z hz
  exact (hK.contDiffAt ((c).open_target.mem_nhds hz)).analyticAt

include hU φ hφ hΘ in
/-- The forward part of the same native FN smooth-inverse obligation is
proved on its entire prescribed domain, independently of that obligation. -/
theorem sameOriginalFN_native_chart_contDiffOn :
    ContDiffOn ℝ ∞ K (c).target :=
  (sameOriginalFN_native_chart_analyticOnNhd R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ).contDiffOn_of_completeSpace

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
