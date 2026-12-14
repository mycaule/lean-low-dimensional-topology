module

public import LowDimensionalTopology.Geometry.Teichmuller.TorusAffineSharpDistortion
public import LowDimensionalTopology.Geometry.Teichmuller.PlaneCoverSharpDistortion
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticCoverDescent
public import LowDimensionalTopology.Geometry.Teichmuller.SmoothQCSharpBeltramiBound
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannStandardModels

/-!
# Smooth representatives with the original QC bound in genus one

The given map lifts through the actual original analytic plane covers. Its
positive period displacement has the same supplied QC bound, and descends
to a smooth positive map. The original equivariant straight-line homotopy
identifies its free homotopy class with that of the given map.

The actual cover, period displacement, descent and homotopy interfaces reuse
Wu Xiaobin's Li-Zhong-QC-formalization, commit
`1c0d5473c020b66ed5106331a38a61536760b9b2` (Apache-2.0).
See `THIRD_PARTY_NOTICES.md`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC

private theorem linearPlane_contMDiff (L : ℂ ≃L[ℝ] ℂ) :
    letI := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L := by
  apply realContMDiff_of_chartMaps complexPlaneRiemannSurface.toRiemannAtlas
    complexPlaneRiemannSurface.toRiemannAtlas L L.continuous
  intro e he g hg
  have he' : e = OpenPartialHomeomorph.refl ℂ := he
  have hg' : g = OpenPartialHomeomorph.refl ℂ := hg
  subst e
  subst g
  simpa [riemannChartMap] using L.contDiff.contDiffOn

private theorem exists_positive_smooth_linearPlane
    (A : ℂ →ₗ[ℝ] ℂ) (hdet : 0 < LinearMap.det A) :
    ∃ E : SmoothSurfaceEquiv complexPlaneRiemannSurface complexPlaneRiemannSurface,
      (∀ z : ℂ, E.toHomeomorph z = A z) ∧
      PreservesComplexOrientation complexPlaneRiemannSurface.toRiemannAtlas
        complexPlaneRiemannSurface.toRiemannAtlas E.toHomeomorph := by
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    exact hdet.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective A
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  let := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
  let E : SmoothSurfaceEquiv complexPlaneRiemannSurface complexPlaneRiemannSurface :=
    { toEquiv := L.toLinearEquiv.toEquiv
      contMDiff_toFun := linearPlane_contMDiff L
      contMDiff_invFun := linearPlane_contMDiff L.symm }
  refine ⟨E, fun _ => rfl, ?_⟩
  intro e he g hg z _
  have he' : e = OpenPartialHomeomorph.refl ℂ := he
  have hg' : g = OpenPartialHomeomorph.refl ℂ := hg
  subst e
  subst g
  change 0 < realJacobian L z
  unfold realJacobian
  rw [ContinuousLinearEquiv.fderiv L]
  exact hdet

universe u

/-- The actual genus-one homotopy class contains a smooth positive map with
the same supplied QC constant, on the unchanged original surfaces. -/
theorem exists_smooth_genusOne_with_original_qc_bound
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (hR : R.HasGenus 1) (f : X ≃ₜ Y) {K : ℝ}
    (hf : letI := R.toRiemannAtlas.toChartedSpace
      letI := S.toRiemannAtlas.toChartedSpace; IsKQCRS f K) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := S.toRiemannAtlas.toChartedSpace
    ∃ (F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
      (_hF : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph),
      ContinuousMap.Homotopic (ContinuousMap.ofClass F.toHomeomorph)
        (ContinuousMap.ofClass f) ∧ IsKQCRS F.toHomeomorph K := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := S.connectedSpace
  have hS : S.HasGenus 1 := by
    obtain ⟨e⟩ := hR
    exact ⟨f.symm.trans e⟩
  obtain ⟨L₀, p₀, hc₀, hd₀, hs₀, hp₀⟩ := s24q_torus_cover (R.hasSourceGenus hR)
  obtain ⟨L₁, p₁, hc₁, hd₁, hs₁, hp₁⟩ := s24q_torus_cover (S.hasSourceGenus hS)
  obtain ⟨F, hF⟩ := s24q_tq_homeo hc₀ hs₀ hp₀ hc₁ hs₁ hp₁ f
  obtain ⟨A, hdet, hA1, hA3, hperiod⟩ := s24q_tq_affine hc₀ hd₀ hp₀ hc₁ hd₁ hp₁ f
    (fun x => (hf.2 x).isSensePreserving) hF
  have hAqc := GenusOne.periodic_affine_part_isKQC L₀ F A hperiod
    (GenusOne.planeCover_lift_isKQC hc₀ hd₀ hc₁ hd₁ f hf F hF)
  obtain ⟨a, ha⟩ := s24q_tq_q hc₀ hs₀ hp₀ hc₁ hs₁ hp₁ hdet hA1 hA3
  have haqc : IsKQCRS a K :=
    GenusOne.planeCover_isKQCRS_of_linear_lift hc₀ hd₀ hs₀ hc₁ hd₁ hAqc ha
  have hahom := s24q_tq_homotopy hc₀ hs₀ hp₀ hc₁ hp₁ f hF hA1 hperiod ha
  have hpa : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      R.toRiemannAtlas p₀ :=
    riemannAnalyticMap_of_contMDiff_ofManifold (k22u_mdifferentiable_contMDiff hd₀)
  have hqa : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      S.toRiemannAtlas p₁ :=
    riemannAnalyticMap_of_contMDiff_ofManifold (k22u_mdifferentiable_contMDiff hd₁)
  obtain ⟨E, hE, hEpos⟩ := exists_positive_smooth_linearPlane A hdet
  obtain ⟨G, hG, hGpos⟩ := analyticCovering_smooth_descent
    complexPlaneRiemannSurface complexPlaneRiemannSurface R.toRiemannSurface S.toRiemannSurface
    hc₀ hc₁ hpa hqa hs₀ hs₁ E hEpos a (fun z => (congrArg p₁ (hE z)).trans (ha z).symm)
  refine ⟨G, hGpos, ?_, ?_⟩
  · rw [hG]
    exact hahom.symm
  · rwa [hG]

/-- The exact original quantitative smoothing conclusion in genus one. -/
theorem quasiconformalSmoothing_of_genus_one
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (hR : R.HasGenus 1) (f : X ≃ₜ Y) {K : ℝ}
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
  let := R.compactSpace
  obtain ⟨F, hF, hhom, hFqc⟩ := exists_smooth_genusOne_with_original_qc_bound R S hR f hf
  exact ⟨F, hF, hhom, (F.beltrami_supNorm_le_of_isKQCRS hF hFqc).trans
    (le_add_of_nonneg_right hε.le)⟩

end LowDimensionalTopology.Geometry.Teichmuller
