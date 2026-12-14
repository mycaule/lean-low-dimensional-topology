/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGlobalAnalyticInverse

/-! Switch from signed length-scaled twist displacements to real twisting
angles. This keeps the full marked inverse on the whole positive orthant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Surfaces.HandlePresentation GammaMeasurableBeltrami


section Rescaling

variable {n : ℕ}
local notation "V" => (Fin n → ℝ) × (Fin n → ℝ)

/-- Convert real radians to twist displacements at the given cuff lengths. -/
def fnScaleAngles (v : V) : V := (v.1, fun j => v.1 j / (2 * Real.pi) * v.2 j)

/-- Recover the full angle at each positive cuff length. -/
def fnUnscaleAngles (v : V) : V := (v.1, fun j => v.2 j / (v.1 j / (2 * Real.pi)))

theorem fnScaleAngles_analyticAt (v : V) : AnalyticAt ℝ fnScaleAngles v := by
  apply analyticAt_fst.prod
  apply analyticAt_pi_iff.mpr
  intro j
  have h₁ := (analyticAt_pi_iff.mp (analyticAt_fst (𝕜 := ℝ) (p := v))) j
  have h₂ := (analyticAt_pi_iff.mp (analyticAt_snd (𝕜 := ℝ) (p := v))) j
  exact (h₁.div analyticAt_const (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mul h₂

theorem fnUnscaleAngles_analyticAt (v : V) (h : ∀ j, 0 < v.1 j) :
    AnalyticAt ℝ fnUnscaleAngles v := by
  apply analyticAt_fst.prod
  apply analyticAt_pi_iff.mpr
  intro j
  have h₁ := (analyticAt_pi_iff.mp (analyticAt_fst (𝕜 := ℝ) (p := v))) j
  have h₂ := (analyticAt_pi_iff.mp (analyticAt_snd (𝕜 := ℝ) (p := v))) j
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  exact h₂.div (h₁.div analyticAt_const hπ) (div_ne_zero (h j).ne' hπ)

end Rescaling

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


/-- The original full FN angle map in the prescribed native Bers chart. -/
def originalFNBersAngleMap (z : E) : F :=
  ((K z).1, Θ (Set.rangeFactorization (finiteFrickeCoordinates hA) ((c).symm z)))

local notation "L" => originalFNBersAngleMap R hp hg hgenus hΓ hfree hA hAlt D₀ Θ

theorem originalFNBersAngleMap_scale (z : E) :
    fnScaleAngles (L z) = K z := by
  change fnScaleAngles (L z) = FN ((c).symm z)
  unfold originalFNBersAngleMap
  simp only [Function.comp_apply, originalFNNativeRescaledCoordinateMap_eq_original]
  rfl

include hφ hΘ in
/-- Both maps are analytic on the respective entire open domains. The inverse
is defined on every positive length and every real lift of the angles. -/
theorem exists_originalFNBersAngleMap_analytic_inverse :
    AnalyticOnNhd ℝ (L) (c).target ∧
    ∃ g : F → E, AnalyticOnNhd ℝ g {v : F | ∀ j, 0 < v.1 j} ∧
      MapsTo (L) (c).target {v : F | ∀ j, 0 < v.1 j} ∧
      MapsTo g {v : F | ∀ j, 0 < v.1 j} (c).target ∧
      LeftInvOn g (L) (c).target ∧ RightInvOn g (L) {v : F | ∀ j, 0 < v.1 j} := by
  obtain ⟨f, hu, hv, hf, ha, hi⟩ := originalFNNativeRescaledCoordinateMap_global_analytic
    R hp hg hgenus hΓ hfree hA hAlt D₀ φ Θ hφ hΘ
  rw [hu, hf] at ha
  rw [hv] at hi
  have hpos (x : E) (hx : x ∈ (c).target) : ∀ j, 0 < (K x).1 j := by
    have h := f.map_source (show x ∈ f.source by rwa [hu])
    rwa [hv, hf] at h
  have hscale := originalFNBersAngleMap_scale R hp hg hgenus hΓ hfree hA hAlt D₀ Θ
  have hrecover (x : E) (hx : x ∈ (c).target) : L x = fnUnscaleAngles (K x) := by
    rw [← hscale x]
    refine Prod.ext rfl ?_
    funext j
    exact (mul_div_cancel_left₀ ((L x).2 j) (div_ne_zero (hpos x hx j).ne'
      (mul_ne_zero (by norm_num) Real.pi_ne_zero))).symm
  have htar (v : F) (h : ∀ j, 0 < v.1 j) : fnScaleAngles v ∈ f.target := by
    rw [hv]
    exact h
  have hm (v : F) (h : ∀ j, 0 < v.1 j) : f.symm (fnScaleAngles v) ∈ (c).target :=
    hu ▸ f.map_target (htar v h)
  refine ⟨?_, f.symm ∘ fnScaleAngles, ?_, fun x hx => hpos x hx, fun v h => hm v h, ?_, ?_⟩
  · exact (show AnalyticOnNhd ℝ (fnUnscaleAngles ∘ K) (c).target from
      fun x hx => (fnUnscaleAngles_analyticAt _ (hpos x hx)).comp (ha x hx)).congr
        (c).open_target (fun x hx => (hrecover x hx).symm)
  · intro v h
    exact (hi (fnScaleAngles v) h).comp (fnScaleAngles_analyticAt v)
  · intro x hx
    rw [Function.comp_apply, hscale, ← hf]
    exact f.left_inv (hu.symm ▸ hx)
  · intro v h
    rw [Function.comp_apply, hrecover _ (hm v h), ← hf, f.right_inv (htar v h)]
    refine Prod.ext rfl ?_
    funext j
    exact mul_div_cancel_left₀ (v.2 j)
      (div_ne_zero (ne_of_gt (h j)) (mul_ne_zero (by norm_num) Real.pi_ne_zero))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
