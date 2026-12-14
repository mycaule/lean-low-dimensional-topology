module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticCoverDescent
public import LowDimensionalTopology.Geometry.Teichmuller.BeltramiCompactBounds
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarking
public import LowDimensionalTopology.Geometry.Surfaces.StandardAutomorphisms
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.NormalizedTorusModel

/-!
# QC bounds for actual plane lifts through original torus coverings

Analytic coordinate sheets transfer the original map's QC bound to its plane
lift. The local-to-global argument uses the same existing LiZhongQC API as
Wu Xiaobin's `h23l_lift_isKQC`, applied here to the actual plane covers. The final
consumer derives its bound from the actual smooth marking's coefficient norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Module
open scoped ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

/-- Original all-chart QC bounds lift through the actual analytic torus covers. -/
theorem plane_lift_isKQC_of_chart_bounds
    {b c : Basis (Fin 2) ℝ ℂ} (T : ComplexTorusModel b) (U : ComplexTorusModel c)
    (f : ComplexTorusCarrier ≃ₜ ComplexTorusCarrier) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ e ∈ T.surface.charts, ∀ g ∈ U.surface.charts,
      LiZhongQC.IsKQC (riemannChartMap e f g) (riemannChartMapDomain e f g) K)
    (F : ℂ ≃ₜ ℂ) (hF : ∀ z : ℂ, U.projection (F z) = f (T.projection z)) :
    LiZhongQC.IsKQC F univ K := by
  apply LiZhongQC.s23_lg isOpen_univ hK F.injective.injOn
  intro z₀ _hz₀
  obtain ⟨e, he, hpe⟩ := T.surface.cover (T.projection z₀)
  obtain ⟨g, hg, hpg⟩ := U.surface.cover (U.projection (F z₀))
  obtain ⟨P, hP, hzP, hPa, hPsub⟩ := analyticLocalHomeomorph_coordinateSheet
    T.analytic_projection T.covering.isLocalHomeomorph
    (OpenPartialHomeomorph.refl ℂ) rfl e he z₀ (by trivial) hpe
  obtain ⟨Q, hQ, hzQ, hQa, hQsub⟩ := analyticLocalHomeomorph_coordinateSheet
    U.analytic_projection U.covering.isLocalHomeomorph
    (OpenPartialHomeomorph.refl ℂ) rfl g hg (F z₀) (by trivial) hpg
  have hPfun : (P : ℂ → ℂ) = e ∘ T.projection := by
    simpa [riemannChartMap] using hP
  have hQfun : (Q : ℂ → ℂ) = g ∘ U.projection := by
    simpa [riemannChartMap] using hQ
  have hPe (z : ℂ) (hz : z ∈ P.source) : T.projection z ∈ e.source :=
    (hPsub hz).2
  have hQg (z : ℂ) (hz : z ∈ Q.source) : U.projection z ∈ g.source :=
    (hQsub hz).2
  have hPk : LiZhongQC.IsKQC P P.source 1 :=
    LiZhongQC.isKQC_one_of_conformal P.open_source
      (analytic_openPartialHomeomorph_isConformalOnto P hPa)
  have hQk : LiZhongQC.IsKQC Q Q.source 1 :=
    LiZhongQC.isKQC_one_of_conformal Q.open_source
      (analytic_openPartialHomeomorph_isConformalOnto Q hQa)
  let V := P.source ∩ F ⁻¹' Q.source
  have hV : IsOpen V := P.open_source.inter (Q.open_source.preimage F.continuous)
  have hzV : z₀ ∈ V := ⟨hzP, hzQ⟩
  have hkey (z : ℂ) (hz : z ∈ V) :
      Q (F z) = riemannChartMap e f g (P z) := by
    rw [hPfun, hQfun]
    change g (U.projection (F z)) = g (f (e.symm (e (T.projection z))))
    rw [e.left_inv (hPe z hz.1), hF z]
  have hmaps : P '' V ⊆ riemannChartMapDomain e f g := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hPfun]
    refine ⟨e.map_source (hPe z hz.1), ?_⟩
    change f (e.symm (e (T.projection z))) ∈ g.source
    rw [e.left_inv (hPe z hz.1), ← hF z]
    exact hQg (F z) hz.2
  have h1 := LiZhongQC.ac_t_isKQC_restrict hPk hV inter_subset_left
  have h2 := LiZhongQC.thm7_1_comp h1 (hf e he g hg) hmaps
  have h3 := LiZhongQC.thm7_1_comp h2 (LiZhongQC.thm7_2_inv hQk) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨F z, hz.2, hkey z hz⟩)
  rw [one_mul, mul_one] at h3
  refine ⟨V, hV, hzV, subset_univ _, LiZhongQC.ad_isKQC_congr h3 ?_⟩
  intro z hz
  simp only [Function.comp_apply]
  rw [← hkey z hz]
  exact (hQk.2.2.1.2.1.leftInvOn_invFunOn hz.2).symm

/-- The actual original smooth positive torus map lifts with the QC constant
computed from its own intrinsic coefficient norm. -/
theorem smooth_plane_lift_isKQC
    {b c : Basis (Fin 2) ℝ ℂ} (T : ComplexTorusModel b) (U : ComplexTorusModel c)
    (f : SmoothSurfaceEquiv T.surface U.surface)
    (hf : PreservesComplexOrientation T.surface.toRiemannAtlas U.surface.toRiemannAtlas
      f.toHomeomorph)
    (F : ℂ ≃ₜ ℂ)
    (hF : ∀ z : ℂ, U.projection (F z) = f.toHomeomorph (T.projection z)) :
    LiZhongQC.IsKQC F univ
      ((1 + (f.beltrami hf).supNorm) / (1 - (f.beltrami hf).supNorm)) := by
  let k := (f.beltrami hf).supNorm
  have hk0 : 0 ≤ k := (f.beltrami hf).supNorm_nonneg
  have hk1 : k < 1 := by
    apply (BeltramiDifferential.supNorm_lt_one_iff (f.beltrami hf)).2
    intro x
    obtain ⟨e, he, hx⟩ := T.surface.cover x
    rw [(f.beltrami hf).abs_eq_coeff ⟨e, he⟩ x hx]
    exact f.beltrami_coeff_norm_lt_one hf ⟨e, he⟩ ⟨e x, e.map_source hx⟩
  have hK : 1 ≤ (1 + k) / (1 - k) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - k)]
    linarith
  apply plane_lift_isKQC_of_chart_bounds T U f.toHomeomorph hK ?_ F hF
  intro e he g hg
  have hC1 := f.chartMap_contDiffOn_real e he g hg
  let P := riemannHomeomorphChart e f.toHomeomorph g
  have hhomeo : LiZhongQC.IsHomeomorphOnto (riemannChartMap e f.toHomeomorph g)
      (riemannChartMapDomain e f.toHomeomorph g)
      ((riemannChartMap e f.toHomeomorph g) '' riemannChartMapDomain e f.toHomeomorph g) := by
    have h := LiZhongQC.isHomeomorphOnto_openPartialHomeomorph P
    change LiZhongQC.IsHomeomorphOnto (riemannChartMap e f.toHomeomorph g)
      P.source ((riemannChartMap e f.toHomeomorph g) '' P.source) at h
    rwa [show P.source = riemannChartMapDomain e f.toHomeomorph g from
      riemannHomeomorphChart_source e f.toHomeomorph g] at h
  apply LiZhongQC.isKQC_of_contDiffOn_jacobian_pos_bound
    (riemannChartMapDomain_isOpen e f.toHomeomorph g f.toHomeomorph.continuous)
    hC1 hhomeo _ hk0 hk1
  · intro z hz
    have h := (f.beltrami hf).coeff_norm_le_supNorm ⟨e, he⟩ ⟨z, hz.1⟩
    rwa [f.beltrami_coeff_eq_chartDilatation hf ⟨e, he⟩ ⟨z, hz.1⟩ g hg hz.2] at h
  · intro z hz
    have hpos := hf e he g hg z hz
    have hd : DifferentiableAt ℝ (riemannChartMap e f.toHomeomorph g) z :=
      (hC1.differentiableOn one_ne_zero).differentiableAt
        ((riemannChartMapDomain_isOpen e f.toHomeomorph g
          f.toHomeomorph.continuous).mem_nhds hz)
    change 0 < LinearMap.det
      (fderiv ℝ (riemannChartMap e f.toHomeomorph g) z : ℂ →ₗ[ℝ] ℂ) at hpos
    rwa [LiZhongQC.det_fderiv_eq_jacobian hd] at hpos

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
