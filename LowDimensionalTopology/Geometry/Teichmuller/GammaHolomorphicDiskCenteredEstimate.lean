/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaHolomorphicDiskLocalEstimate

/-! The local factor-three estimate at every actual marked center, obtained
by the proved global reference change on the original Gamma spaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC GammaMeasurableBeltrami

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "E" => gammaEquiv R hg hR hP hΓ hfree hp

/-- The explicit unconditional local estimate at an arbitrary original
center, with the full-log distance and original holomorphic disk. -/
theorem gamma_holomorphicDisk_local_three_bound :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ (f : ℂ → TeichGamma Γ), ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Z) ω f (ball 0 1) →
      ∀ t : ℂ, ‖t‖ < 1 / 3 →
        2 * teichDistanceGamma (f 0) (f t) ≤
          Real.log ((1 + 3 * ‖t‖) / (1 - 3 * ‖t‖)) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  dsimp only
  intro f hf t ht
  obtain ⟨M, hM⟩ := Quotient.exists_rep ((E).symm (f 0))
  have hS : M.surface.HasGenus g := by
    obtain ⟨e⟩ := hR
    exact ⟨M.marking.toHomeomorph.symm.trans e⟩
  let S := M.surface
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let := S.t2Space
  let := S.connectedSpace
  let := S.compactSpace
  let e : X ≃ₜ M.carrier := M.marking.toHomeomorph
  have he : IsQCRS e := M.marking.isQCRS_of_compact M.orientation_preserving
  obtain ⟨Γ₁, p₁, hΓ₁, hfree₁, hp₁⟩ :=
    s22hg_exists_fuchsian_uniformization hg (S.hasSourceGenus hS)
  obtain ⟨τ, hτ⟩ := hp₁.2.2.1 (e (p UpperHalfPlane.I))
  obtain ⟨w, hw, _⟩ := exists_lift hp hp₁ e UpperHalfPlane.I τ hτ
  let := gammaQCMetricSpace S hg hS hΓ₁ hfree₁ hp₁
  let := gammaBersChartedSpace S hg hS hΓ₁ hfree₁ hp₁
  let := gammaBers_isManifold S hg hS hΓ₁ hfree₁ hp₁
  let T := referenceGammaEquiv R S hg hR hS e he hΓ hΓ₁ hp hp₁
  have hT0 : T (f 0) = TeichGamma.origin Γ₁ := by
    change (gammaEquiv S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁)
      (referenceChangeEquiv R S hg hR hS e he ((E).symm (f 0))) = _
    rw [← hM]
    change (gammaEquiv S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁)
      (referenceChangeEquiv R S hg hR hS e he (mk M)) = _
    exact (congrArg (gammaEquiv S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁)
      (referenceChangeEquiv_marked_center R hg hR M hS he)).trans
        (gammaEquiv_basePoint S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁)
  have hsource (c : TeichGamma Γ) :
      sourceGammaEquiv S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁ (T c) =
        SourceReferenceChange.quotientMap e he (sourceGammaEquiv R hg hR hP hΓ hfree hp c) := by
    simp only [T, referenceGammaEquiv, gammaEquiv, referenceChangeEquiv,
      Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
    rfl
  have hdist : teichDistanceGamma (T (f 0)) (T (f t)) = teichDistanceGamma (f 0) (f t) := by
    rw [sourceGammaEquiv_distance S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁,
      hsource, hsource, SourceReferenceChange.teichDistance_quotientMap e he,
      ← sourceGammaEquiv_distance R hg hR hP hΓ hfree hp]
  have hT := (referenceGammaEquiv_contMDiff_bothDirections R S hg hR hS
    e he hΓ hΓ₁ hp hp₁ w hw).1
  have hlocal := gamma_holomorphicDisk_origin_local_three_bound S hg hS hΓ₁ hp₁
    (T ∘ f) (hT.comp_contMDiffOn hf) hT0 t ht
  change 2 * teichDistanceGamma (T (f 0)) (T (f t)) ≤ _ at hlocal
  rwa [hdist] at hlocal

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
