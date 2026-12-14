module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRegularAffineStretch
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredPositiveIdentityMarking
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredHomologicalQCClass
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalRegularAffineHyperbolic

/-! Genuine measured charts and their stretch force the original hyperbolic modular type. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC NativeMinimizers

theorem homotopic_conjugate_of_homotopic_id
    {X : Type} [TopologicalSpace X] (m h : X ≃ₜ X)
    (hm : ContinuousMap.Homotopic (ContinuousMap.ofClass (Homeomorph.refl X))
      (ContinuousMap.ofClass m)) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass ((m.trans h).trans m.symm))
      (ContinuousMap.ofClass h) := by
  change ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.ofClass m) at hm
  have hinv₀ := hm.symm.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass m.symm))
  have hcancel : (ContinuousMap.ofClass m).comp (ContinuousMap.ofClass m.symm) =
      ContinuousMap.id X := by
    ext x
    exact m.apply_symm_apply x
  rw [hcancel, ContinuousMap.id_comp] at hinv₀
  have H := hinv₀.symm.comp ((ContinuousMap.Homotopic.refl (ContinuousMap.ofClass h)).comp hm.symm)
  have hleft : (ContinuousMap.ofClass m.symm).comp
      ((ContinuousMap.ofClass h).comp (ContinuousMap.ofClass m)) =
      ContinuousMap.ofClass ((m.trans h).trans m.symm) := by
    ext x
    rfl
  rw [hleft, ContinuousMap.id_comp, ContinuousMap.comp_id] at H
  exact H

/-- The raw measured coordinates construct the new complex structure and a
genuine positive smooth marking in the identity homotopy class. The conclusion
uses the original full-log marked metric and the given actual QC representative. -/
theorem hyperbolic_of_measured_charts
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {F G : SingularMeasuredFoliation R} {h : X ≃ₜ X} {l : ℝ}
    (hl : 1 < l) (hc : HasRawCharts F G) (hd : MeasuredChanges F G h l l⁻¹)
    (hsing : h '' F.atlas.singular = F.atlas.singular)
    (_hh : let := R.toRiemannAtlas.toChartedSpace
      IsOrientationPreservingRS h) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ γ : SourceQCModular.Aut X,
      ContinuousMap.Homotopic (ContinuousMap.ofClass h) (SourceQCModular.continuousMap γ) →
        IsHyperbolic R (SourceQCModular.mk γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro γ hhom
  have hpositive := preservesHomologicalOrientationAt_of_homotopic_qc R γ h hhom
  let S := measuredClosedRiemannSurface hc hd.1
  obtain ⟨m, hm, hmid⟩ := exists_positive_smooth_identity_of_positive_charts R S hg hR
    (fun _ he => (rawCoefficient_spec he).2)
  have hconj := (homotopic_conjugate_of_homotopic_id m.toHomeomorph h hmid).trans hhom
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  obtain ⟨Q, hQ, hQne, hregular⟩ := exists_measured_quadraticDifferential hc hd.1
  have hf := measured_regular_axis_charts hc hd.1 Q hQ hregular h l hl hd.2 hsing hpositive
  exact hyperbolic_of_regular_affine_stretch R S hg hR m hm h Q hQne
    (by nlinarith [hl]) hf.regular_iff hf.regular γ hconj

end LowDimensionalTopology.Geometry.Teichmuller.Measured
