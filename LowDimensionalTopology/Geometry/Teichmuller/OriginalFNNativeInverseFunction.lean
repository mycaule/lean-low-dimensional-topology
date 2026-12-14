/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeForwardAnalytic
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNNativeSmoothInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The inverse-function step for the actual original native FN map. The
forward map is already analytic. Full derivative surjectivity, together with
the actual equal real dimensions, supplies genuine smooth local inverses.
Each inverse chart is restricted to the original Bers chart target. -/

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
    (hRigid : Unproved.Teichmuller.OriginalFNMarkedCoordinateRigidity
      R hg hgenus hA hAlt D₀ φ Θ)
    (hRealize : Unproved.Teichmuller.OriginalFNMarkedGluingRealization
      R hg hgenus hA hAlt D₀ φ Θ)

local notation "T" => TeichmullerSpace R
local notation "E" => Fin (3*g-3) → ℂ
local notation "F" => (Fin (3*g-3) → ℝ) × (Fin (3*g-3) → ℝ)
local notation "C" => canonicalComplexChartedSpace R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "K" => FN ∘ OpenPartialHomeomorph.symm c
local notation "Compat" => Unproved.Teichmuller.OriginalFNNativeSmoothInverse
  R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize

private theorem originalFN_forward_real_finrank (n : ℕ) :
    Module.finrank ℝ (Fin n → ℂ) =
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_prod, Module.finrank_self, mul_one]
  omega

/-- The original smooth-inverse obligation follows from surjectivity of
the derivative of its literal forward map at every actual Bers coordinate.
No FN inverse regularity is used in constructing these local inverses. -/
theorem sameOriginalFN_native_smoothInverse_of_fderiv_surjective
    (hSurj : ∀ z ∈ (c).target, Function.Surjective (fderiv ℝ K z)) : Compat := by
  let := C
  have hK : ContDiffOn ℝ ∞ K (c).target :=
    sameOriginalFN_native_chart_contDiffOn R hp hg hgenus hΓ hfree hsmooth
      hA hAlt D₀ hU φ Θ hφ hΘ
  have hbij (z : E) (hz : z ∈ (c).target) :
      Function.Bijective (fderiv ℝ K z) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (originalFN_forward_real_finrank (3*g-3))).mpr (hSurj z hz), hSurj z hz⟩
  let A (z : E) (hz : z ∈ (c).target) : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ K z).toLinearMap (hbij z hz)).toContinuousLinearEquiv
  have hAcoe (z : E) (hz : z ∈ (c).target) :
      (A z hz : E →L[ℝ] F) = fderiv ℝ K z := by
    ext1 v
    rfl
  change ∀ z ∈ (c).target, ∃ f : OpenPartialHomeomorph E F,
    z ∈ f.source ∧ f.source ⊆ (c).target ∧
    (∀ y ∈ f.source, f y = K y) ∧
    ContDiffOn ℝ ∞ (f : E → F) f.source ∧
    ContDiffOn ℝ ∞ (f.symm : F → E) f.target
  intro z hz
  have hKz : ContDiffAt ℝ ∞ K z := hK.contDiffAt ((c).open_target.mem_nhds hz)
  have hderiv : HasFDerivAt K (A z hz : E →L[ℝ] F) z := by
    rw [hAcoe z hz]
    exact (hKz.differentiableAt (by simp)).hasFDerivAt
  let f₀ := hKz.toOpenPartialHomeomorph K hderiv (by simp)
  let f := f₀.restrOpen (c).target (c).open_target
  have hzf : z ∈ f.source :=
    ⟨hKz.mem_toOpenPartialHomeomorph_source hderiv (by simp), hz⟩
  have hsource : f.source ⊆ (c).target := fun _ hy => hy.2
  have hf : (f : E → F) = K := rfl
  refine ⟨f, hzf, hsource, fun y _ => congrFun hf y, ?_, ?_⟩
  · rw [hf]
    exact hK.mono hsource
  · intro w hw
    have hy : f.symm w ∈ (c).target := hsource (f.map_target hw)
    have hKy : ContDiffAt ℝ ∞ K (f.symm w) :=
      hK.contDiffAt ((c).open_target.mem_nhds hy)
    have hdy : HasFDerivAt (f : E → F) (A (f.symm w) hy : E →L[ℝ] F) (f.symm w) := by
      rw [hf, hAcoe (f.symm w) hy]
      exact (hKy.differentiableAt (by simp)).hasFDerivAt
    exact (f.contDiffAt_symm hw hdy (hf.symm ▸ hKy)).contDiffWithinAt

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
