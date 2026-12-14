module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQCSharpBeltramiBound
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.LowGenusQC

/-!
# A conformal representative of the original genus-zero QC homotopy class

The actual sphere coordinates and positive sphere homotopy give a Möbius
representative. Keeping its conformality gives the exact coefficient bound
zero in the original atlases and hence the requested quantitative smoothing.

The sphere homotopy and its transport follow Wu Xiaobin's proved
`s24q_genus_zero_of_model` argument in `Lemmas/LowGenusQC.lean`, keeping the
conformal conclusion which its final QC statement forgets. Source:
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

universe u

/-- The supplied QC homotopy class of the original genus-zero surfaces has
an actual conformal homeomorphism as representative. -/
theorem exists_conformal_genusZero_in_qc_homotopy_class
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (hR : R.HasGenus 0) (f : X ≃ₜ Y)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsQCRS f) :
    ∃ c : X ≃ₜ Y, RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas c ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass c) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := S.connectedSpace
  let := R.compactSpace
  let := S.compactSpace
  have hS : S.HasGenus 0 := by
    obtain ⟨e⟩ := hR
    exact ⟨f.symm.trans e⟩
  obtain ⟨c₀, hc₀⟩ := s24q_sphere_model (R.hasSourceGenus hR)
  obtain ⟨c₁, hc₁⟩ := s24q_sphere_model (S.hasSourceGenus hS)
  obtain ⟨K, hK⟩ := hf
  let x : X := c₀.symm ((0 : ℂ) : OnePoint ℂ)
  have hx : c₀ x = ((0 : ℂ) : OnePoint ℂ) := c₀.apply_symm_apply _
  have hLW0 := rc_hloc_of_sensePreserving (s23_localMapDomain_isOpen f.continuous x)
    (s24q_lm_continuousOn f f.continuous x) (s23_c1_injOn_localMapExpr f.injective x)
    (hK.2 x).isSensePreserving (s23_h_center f x).1
  have hLW1 := s24q_lm_pre c₀ hc₀ f x hLW0
  have hLW2 := s24q_lm_post (c₀.symm.trans f) c₁ hc₁ (c₀ x) hLW1
  rw [hx] at hLW2
  obtain ⟨γ, H, hH0, hH1⟩ := s24q_sphere_homotopic_mobius ((c₀.symm.trans f).trans c₁) hLW2
  obtain ⟨T, hT, hTb⟩ := s24q_mb_homeo γ
  have hc₁s : IsBiholomorphic (c₁.symm : OnePoint ℂ → Y) :=
    IsBiholomorphic.homeomorph_symm hc₁
  refine ⟨c₀.trans (T.trans c₁.symm),
    (analyticHomeomorph_iff_sourceBiholomorphic R.toRiemannAtlas S.toRiemannAtlas _).mpr
      (hc₁s.comp (hTb.comp hc₀)), ?_⟩
  refine ⟨⟨⟨fun p => c₁.symm (H (p.1, c₀ p.2)), ?_⟩, ?_, ?_⟩⟩
  · exact c₁.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (c₀.continuous.comp continuous_snd)))
  · intro s
    change c₁.symm (H (0, c₀ s)) = f s
    rw [hH0]
    simp
  · intro s
    change c₁.symm (H (1, c₀ s)) = c₁.symm (T (c₀ s))
    rw [hH1, hT]

/-- The exact original smoothing estimate holds for every genus-zero QC map. -/
theorem quasiconformalSmoothing_of_genus_zero
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (hR : R.HasGenus 0) (f : X ≃ₜ Y) {K : ℝ} (hK : 1 ≤ K)
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsKQCRS f K)
    {ε : ℝ} (hε : 0 < ε) :
    letI := R.compactSpace
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (ContinuousMap.ofClass f) ∧
      (F.beltrami hF).supNorm ≤ (K - 1) / (K + 1) + ε := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.compactSpace
  obtain ⟨c, hc, hhom⟩ := exists_conformal_genusZero_in_qc_homotopy_class R S hR f ⟨K, hf⟩
  let F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface :=
    SmoothSurfaceEquiv.ofConformalHomeomorph _ _ c hc
  have hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_preservesComplexOrientation _ _ c hc
  have hFhome : F.toHomeomorph = c :=
    SmoothSurfaceEquiv.ofConformalHomeomorph_toHomeomorph _ _ c hc
  have hFqc : IsKQCRS F.toHomeomorph 1 := by
    rw [hFhome]
    exact (isKQCRS_one_iff c).mpr
      ((analyticHomeomorph_iff_sourceBiholomorphic R.toRiemannAtlas S.toRiemannAtlas c).mp hc)
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFhome]
    exact hhom.symm
  · have hb := F.beltrami_supNorm_le_of_isKQCRS hF hFqc
    simp only [sub_self, zero_div] at hb
    exact hb.trans (add_nonneg
      (div_nonneg (sub_nonneg.mpr hK) (by linarith)) hε.le)

end LowDimensionalTopology.Geometry.Teichmuller
