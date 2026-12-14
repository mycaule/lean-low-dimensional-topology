module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularAxisCharts

/-! Regular-locus affine maps compare conformally across all quadratic zeros. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u v w
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y]
variable {Z : Type w} [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- Holomorphicity off the zeros of a genuine quadratic differential extends
over every zero by the ordinary complex removable singularity theorem. -/
theorem mdifferentiable_of_regular_quadratic
    [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0) (f : X ≃ₜ Y)
    (hf : ∀ p, IsRegularPoint q p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro p
  have hcenter := s23_h_center f p
  have hfr : ∃ᶠ y in 𝓝 ((chartAt ℂ p).symm (chartAt ℂ p p)), IsRegularPoint q y := by
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact s26d_a_frequently_regular hq hqne p
  have hpunctq := s26d_a_eventually_ne_zero hq p
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) hfr
  have hΩ : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), z ∈ localMapDomain f p :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((s23_localMapDomain_isOpen f.continuous p).mem_nhds hcenter.1)
  have hpunct : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      DifferentiableAt ℂ (localMapExpr f p) z := by
    filter_upwards [hpunctq, hΩ] with z hzq hz
    have hreg := (s26d_a_isRegularPoint_iff hq p hz.1).mpr hzq
    have hd := (s23_mdifferentiableAt_iff ((chartAt ℂ p).map_target hz.1) hz.2).mp
      (hf ((chartAt ℂ p).symm z) hreg)
    have hd' := hd.2
    rw [(chartAt ℂ p).right_inv hz.1] at hd'
    change DifferentiableAt ℂ
      (fun w => chartAt ℂ (f p) (f ((chartAt ℂ p).symm w))) z
    exact hd'
  have hcont : ContinuousAt (localMapExpr f p) (chartAt ℂ p p) := by
    change Tendsto (localMapExpr f p) (𝓝 (chartAt ℂ p p))
      (𝓝 (localMapExpr f p (chartAt ℂ p p)))
    rw [hcenter.2]
    exact localMapExpr_tendsto_center f p
  exact (s23_mdifferentiableAt_iff (mem_chart_source ℂ p)
    (mem_chart_source ℂ (f p))).mpr
      ⟨f.continuous.continuousAt,
        (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct hcont).differentiableAt⟩

/-- Two actual maps with the same regular affine law differ holomorphically
at every regular target point. -/
theorem HasRegularAxisCharts.comparison_mdifferentiableAt
    [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    {f : X ≃ₜ Y} {g : X ≃ₜ Z} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Z → ℂ → ℂ} {K : ℝ}
    (hf : HasRegularAxisCharts f q r K) (hg : HasRegularAxisCharts g q s K)
    (y : Y) (hy : IsRegularPoint r y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f.symm.trans g) y := by
  let p := f.symm y
  have hp : IsRegularPoint q p := (hf.regular_iff p).mpr (by simpa only [p, f.apply_symm_apply] using hy)
  obtain ⟨A, B, hA, hB, hF⟩ := hf.regular p hp
  obtain ⟨C, hC, hG⟩ := hg.anyInitialNaturalParameter p hp hA
  have hB' : IsNaturalParameterAt r y B := by simpa only [p, f.apply_symm_apply] using hB
  let H := f.symm.trans g
  have hC' : IsNaturalParameterAt s (H y) C := hC
  obtain ⟨hback, hcancel⟩ := utm_x1_localMapExpr_symm f y
  have hrel : ∀ᶠ z in 𝓝 (chartAt ℂ y y), C (localMapExpr H y z) = B z := by
    filter_upwards [hback.eventually hF, hback.eventually hG, hcancel,
      localMapExpr_trans_germ f.symm g y] with z hzF hzG hzcan hzcomp
    rw [hzcan] at hzF
    rw [hzcomp]
    exact hzG.trans hzF.symm
  have hcenter := s23_h_center H y
  have hcont : ContinuousAt (localMapExpr H y) (chartAt ℂ y y) := by
    change Tendsto (localMapExpr H y) (𝓝 (chartAt ℂ y y))
      (𝓝 (localMapExpr H y (chartAt ℂ y y)))
    rw [hcenter.2]
    exact localMapExpr_tendsto_center H y
  have hd : DifferentiableAt ℂ (localMapExpr H y) (chartAt ℂ y y) :=
    s26d_a_differentiableAt_of_comp hcont
      (by rw [hcenter.2]; exact hC'.1)
      (by rw [hcenter.2]; exact hC'.2.2.1) hB'.1.differentiableAt hrel
  exact (s23_mdifferentiableAt_iff (mem_chart_source ℂ y)
    (mem_chart_source ℂ (H y))).mpr ⟨H.continuous.continuousAt, hd⟩

/-- No quasiconformality or zero-order condition is needed to conclude that
the actual comparison homeomorphism is biholomorphic. -/
theorem HasRegularAxisCharts.comparison_biholomorphic
    [T2Space Y] [ConnectedSpace Y] [T2Space Z] [ConnectedSpace Z]
    [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z]
    {f : X ≃ₜ Y} {g : X ≃ₜ Z} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ}
    {s : Z → ℂ → ℂ} {K : ℝ}
    (hf : HasRegularAxisCharts f q r K) (hg : HasRegularAxisCharts g q s K)
    (hr : IsHolQuadDiff r) (hrne : r ≠ 0) (hs : IsHolQuadDiff s) (hsne : s ≠ 0) :
    IsBiholomorphic (f.symm.trans g) := by
  have hforward := mdifferentiable_of_regular_quadratic hr hrne (f.symm.trans g)
    (hf.comparison_mdifferentiableAt hg)
  have hbackward := mdifferentiable_of_regular_quadratic hs hsne (g.symm.trans f)
    (hg.comparison_mdifferentiableAt hf)
  exact ⟨hforward, (f.symm.trans g).symm, hbackward,
    (f.symm.trans g).symm_apply_apply, (f.symm.trans g).apply_symm_apply⟩

end LowDimensionalTopology.Geometry.Teichmuller
