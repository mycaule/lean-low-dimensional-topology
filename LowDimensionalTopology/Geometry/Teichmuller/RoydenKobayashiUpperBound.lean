/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaKobayashiExtremalDiskBound
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceGammaChange
public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceFrickeAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiContraction

/-! The sharp Kobayashi upper bound on every pair of original Gamma
points. Move the actual first marking to the identity marking, use the
actual extremal coefficient disk, and return through the proved global
biholomorphic reference change. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped UpperHalfPlane Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC GammaMeasurableBeltrami KobayashiCore

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "E" => gammaEquiv R hg hR hP hΓ hfree hp

/-- The sharp extended-value upper bound for the actual original Gamma
QC quotient with its original Bers complex structure. -/
theorem gamma_kobayashiEDist_le_teichDistance :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ a b : TeichGamma Γ,
      kobayashiEDist (d := 3 * g - 3) a b ≤ ENNReal.ofReal (2 * teichDistanceGamma a b) := by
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
  intro a b
  obtain ⟨M, hM⟩ := Quotient.exists_rep ((E).symm a)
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
  have hTa : T a = TeichGamma.origin Γ₁ := by
    change (gammaEquiv S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁)
      (referenceChangeEquiv R S hg hR hS e he ((E).symm a)) = _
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
  have hdist : teichDistanceGamma (T a) (T b) = teichDistanceGamma a b := by
    rw [sourceGammaEquiv_distance S hg hS hP hΓ₁ (s27g_actsFreely hp₁) hp₁,
      hsource, hsource, SourceReferenceChange.teichDistance_quotientMap e he,
      ← sourceGammaEquiv_distance R hg hR hP hΓ hfree hp]
  obtain ⟨hT, hTi⟩ := referenceGammaEquiv_contMDiff_bothDirections R S hg hR hS
    e he hΓ hΓ₁ hp hp₁ w hw
  have hκ : kobayashiEDist (d := 3 * g - 3) (T a) (T b) =
      kobayashiEDist (d := 3 * g - 3) a b := kobayashiEDist_equiv T hT hTi a b
  have hupper := gamma_kobayashiEDist_origin_le_teichDistance S hg hS hΓ₁ hp₁ (T b)
  rw [← hTa] at hupper
  rw [hκ, hdist] at hupper
  exact hupper

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
