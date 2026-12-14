module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothTeichmullerMapApproximation

/-!
# Quantitative QC smoothing in the original genus greater than one

The actual extremal representative has no larger dilatation than the supplied
map. Its quadratic differential yields the proved regularized sequence and
the smooth correction into the original target. This establishes the exact
intrinsic tensor estimate and the original free homotopy class in this genus
range. The unrestricted smoothing proposition also includes the low genera.

The original extremal theorem is Wu Xiaobin's Li-Zhong-QC-formalization,
commit `1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

universe u

/-- Every original `K`-QC map of genus greater than one has a positive smooth
representative of the same free homotopy class, with the unchanged sharp
intrinsic Beltrami bound plus any positive error. -/
theorem quasiconformalSmoothing_of_genus_gt_one
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (f : X ≃ₜ Y)
    {K : ℝ} (hK : 1 ≤ K)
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
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨f₀, hhom, hkind, hext, _⟩ :=
    R.exists_unique_teichmuller_extremal S hg hR f ⟨K, hf⟩
  have hmax : maxDilatationRS f₀ ≤ ENNReal.ofReal K :=
    (hext.2 f ⟨K, hf⟩ hhom.symm).trans (maxDilatationRS_le hf)
  have hqc : IsKQCRS f₀ K := s29_m_isKQCRS_of_le hext.1 hK hmax
  rcases hkind with han | ⟨q, q', k, ht⟩
  · let F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface :=
      SmoothSurfaceEquiv.ofConformalHomeomorph _ _ f₀ han
    have hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph :=
      SmoothSurfaceEquiv.ofConformalHomeomorph_preservesComplexOrientation _ _ f₀ han
    have hFhome : F.toHomeomorph = f₀ :=
      SmoothSurfaceEquiv.ofConformalHomeomorph_toHomeomorph _ _ f₀ han
    refine ⟨F, hF, ?_, ?_⟩
    · rw [hFhome]
      exact hhom.symm
    · have hFqc : IsKQCRS F.toHomeomorph K := by rwa [hFhome]
      exact (F.beltrami_supNorm_le_of_isKQCRS hF hFqc).trans
        (le_add_of_nonneg_right hε.le)
  · have hKt : (1 + k) / (1 - k) ≤ K := by
      rw [(teichmullerMap_beltrami ht).2] at hmax
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ K)).mp hmax
    have hk : k ≤ (K - 1) / (K + 1) := by
      have hc := (div_le_iff₀ (sub_pos.mpr ht.k_lt_one)).mp hKt
      apply (le_div_iff₀ (by linarith : 0 < K + 1)).mpr
      nlinarith
    obtain ⟨F, hF, hFhom, hFnorm⟩ :=
      exists_smooth_teichmullerMap_approximation R S hg hR f₀ q q' ht hε
    exact ⟨F, hF, hFhom.trans hhom.symm, hFnorm.trans (add_le_add hk (le_refl ε))⟩

end LowDimensionalTopology.Geometry.Teichmuller
