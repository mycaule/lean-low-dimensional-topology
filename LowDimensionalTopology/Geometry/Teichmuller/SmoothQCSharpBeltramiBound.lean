module

public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarking
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The sharp QC bound for the original continuous Beltrami tensor

The supplied QC bound controls the coefficient almost everywhere in each
preferred chart. Its actual continuity upgrades this bound to every chart
point. Compactness then gives the same bound for the native supremum norm.

The planar QC estimate is Wu Xiaobin's `isKQC_maxDilatation_le`, from
Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

namespace SmoothSurfaceEquiv

universe u v

/-- The original smooth tensor obeys the sharp supplied QC bound at every
point, including points outside the initial almost-everywhere estimate. -/
theorem beltrami_abs_le_of_isKQCRS
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (f : SmoothSurfaceEquiv R S)
    (hf : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas f.toHomeomorph)
    {K : ℝ} (hK : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsKQCRS f.toHomeomorph K)
    (x : X) : (f.beltrami hf).abs x ≤ (K - 1) / (K + 1) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let e := chartAt ℂ x
  let g := chartAt ℂ (f.toHomeomorph x)
  have he : e ∈ R.charts := chart_mem_atlas ℂ x
  have hg : g ∈ S.charts := chart_mem_atlas ℂ (f.toHomeomorph x)
  let F := riemannChartMap e f.toHomeomorph g
  let D := riemannChartMapDomain e f.toHomeomorph g
  let k := (K - 1) / (K + 1)
  have hlocal : LiZhongQC.IsKQC F D K := hK.2 x
  have hD : IsOpen D :=
    riemannChartMapDomain_isOpen e f.toHomeomorph g f.toHomeomorph.continuous
  have hcont : ContinuousOn (LiZhongQC.complexDilatation F) D :=
    f.continuousOn_chartDilatation hf e he g hg
  have hmaxae : (fun z => max ‖LiZhongQC.complexDilatation F z‖ k)
      =ᵐ[volume.restrict D] (fun _ => k) := by
    filter_upwards [(LiZhongQC.isKQC_maxDilatation_le hlocal).2] with z hz
    exact max_eq_right hz
  have hmax : EqOn (fun z => max ‖LiZhongQC.complexDilatation F z‖ k)
      (fun _ => k) D :=
    Measure.eqOn_open_of_ae_eq hmaxae hD
      (continuous_max.comp_continuousOn (hcont.norm.prodMk continuousOn_const))
      continuousOn_const
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hfx : f.toHomeomorph (e.symm (e x)) ∈ g.source := by
    rw [e.left_inv hx]
    exact mem_chart_source ℂ (f.toHomeomorph x)
  have hxD : e x ∈ D := ⟨e.map_source hx, hfx⟩
  rw [BeltramiDifferential.abs_eq_coeff _ ⟨e, he⟩ x hx,
    f.beltrami_coeff_eq_chartDilatation hf ⟨e, he⟩ ⟨e x, e.map_source hx⟩ g hg hfx]
  exact (le_max_left _ _).trans_eq (hmax hxD)

/-- On the original compact source, the actual continuous tensor has the same
sharp bound as the supplied QC homeomorphism. -/
theorem beltrami_supNorm_le_of_isKQCRS
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {R : RiemannSurface X} {S : RiemannSurface Y}
    (f : SmoothSurfaceEquiv R S)
    (hf : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas f.toHomeomorph)
    {K : ℝ} (hK : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsKQCRS f.toHomeomorph K) :
    (f.beltrami hf).supNorm ≤ (K - 1) / (K + 1) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  have hk : 0 ≤ (K - 1) / (K + 1) :=
    div_nonneg (sub_nonneg.mpr hK.1) (by linarith [hK.1])
  change ‖(f.beltrami hf).abs‖ ≤ (K - 1) / (K + 1)
  apply ((f.beltrami hf).abs.norm_le hk).2
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg ((f.beltrami hf).abs_nonneg x)]
  exact f.beltrami_abs_le_of_isKQCRS hf hK x

end SmoothSurfaceEquiv

end LowDimensionalTopology.Geometry.Teichmuller
