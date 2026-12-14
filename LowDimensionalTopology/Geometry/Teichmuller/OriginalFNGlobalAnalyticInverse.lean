/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticOpenCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNativeSmoothInverseProof

/-! The actual length and signed length-scaled twist map has a single real
analytic inverse on the entire positive-length domain. We retain the specified
native Bers coordinates and the same global lift of the twist phases. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : LiZhongQC.ActsFreely Γ)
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

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "F" => (I → ℝ) × (I → ℝ)
local notation "hsmooth" => (quasiconformalSmoothing_proved)
local notation "c" => nativeWeilPeterssonCoordinateChart
  R hp hg hgenus hΓ hfree hsmooth (basePoint R)
local notation "FN" => originalFNNativeRescaledCoordinateMap R hg hgenus hA hAlt D₀ Θ
local notation "K" => FN ∘ OpenPartialHomeomorph.symm c

include hφ hΘ in
/-- The native map with the length-scaled real twists is onto exactly the
domain of positive cuff lengths, with every real twist allowed. -/
theorem originalFNNativeRescaledCoordinateMap_bijOn :
    BijOn FN univ {v : F | ∀ j, 0 < v.1 j} := by
  have hU := originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
  have hRigid := originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
  have hRealize := originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
  let H := sameOriginalFNPointwiseEquiv R hg hgenus hA hAlt D₀
    hU φ Θ hφ hΘ hRigid hRealize
  have hval (x : T) : FN x =
      ((fun j => ((H x).1 j : ℝ)), fun j => ((H x).1 j : ℝ) / (2 * Real.pi) * (H x).2 j) := by
    rw [originalFNNativeRescaledCoordinateMap_eq_original]
    rfl
  refine ⟨?_, (sameOriginalFN_native_injective R hg hgenus hA hAlt D₀
    hU φ Θ hφ hΘ hRigid hRealize).injOn, ?_⟩
  · intro x _
    rw [hval]
    exact fun j => ((H x).1 j).property
  · intro v hv
    let l : I → Ioi (0 : ℝ) := fun j => ⟨v.1 j, hv j⟩
    let θ : I → ℝ := fun j => v.2 j / (v.1 j / (2 * Real.pi))
    refine ⟨H.symm (l, θ), mem_univ _, ?_⟩
    rw [hval, H.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext j
    exact mul_div_cancel₀ (v.2 j)
      (div_ne_zero (ne_of_gt (hv j)) (mul_ne_zero (by norm_num) Real.pi_ne_zero))

include hφ hΘ in
/-- In the native Bers chart the literal FN expression is a real analytic
diffeomorphism from the whole chart image to the full coordinate domain. -/
theorem originalFNNativeRescaledCoordinateMap_global_analytic :
    ∃ f : OpenPartialHomeomorph E F,
      f.source = (c).target ∧ f.target = {v : F | ∀ j, 0 < v.1 j} ∧ (f : E → F) = K ∧
      AnalyticOnNhd ℝ (f : E → F) f.source ∧
      AnalyticOnNhd ℝ (f.symm : F → E) f.target := by
  have hU := originalFNTwistPhaseAnalytic_proved D₀ hg hgenus hA hAlt
  have hRigid := originalFNMarkedCoordinateRigidity_proved R hg hgenus hA hAlt D₀ φ Θ
  have hRealize := originalFNMarkedGluingRealization_proved R hg hgenus hA hAlt D₀ φ Θ
  obtain ⟨left, hl⟩ := D₀.exists_copyLeftLabels
  have hvel := sameOriginalFN_exists_twist_velocity R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hl
  have hsurj := sameOriginalFN_native_fderiv_surjective_of_twist_velocity
    R hp hg hgenus hΓ hfree hsmooth hA hAlt D₀ hU φ Θ hφ hΘ hRigid hRealize left hvel
  have ha := sameOriginalFN_native_chart_analyticOnNhd R hp hg hgenus hΓ hfree hsmooth
    hA hAlt D₀ hU φ Θ hφ hΘ
  have hd : Module.finrank ℝ E = Module.finrank ℝ F := by
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self, mul_one]
    omega
  have hc : (c).source = univ := by
    let := canonicalComplexChartedSpace R hg hgenus
      (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
    exact eq_univ_of_forall (fun x => mem_chart_source E x)
  have hb := originalFNNativeRescaledCoordinateMap_bijOn R hg hgenus hA hAlt D₀ φ Θ hφ hΘ
  have hb' := (c).symm.bijOn
  rw [OpenPartialHomeomorph.symm_target, hc] at hb'
  obtain ⟨f, hu, hv, hf, hi⟩ := exists_analytic_openPartialHomeomorph_of_bijOn
    (K) (c).open_target hd (hb.comp hb') ha hsurj
  refine ⟨f, hu, hv, hf, ?_, hv.symm ▸ hi⟩
  rw [hu, hf]
  exact ha

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
