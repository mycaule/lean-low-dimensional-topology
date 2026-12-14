/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ComplexHomologicalOrientation

/-! The original positive smooth marking preserves the automatically
constructed complex homological orientation. The derivative is used only
for that actual smooth diffeomorphism; later topological transports use
their genuine marked homotopies instead. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- Positive original chart Jacobians give actual local homology
orientation preservation by the specified smooth surface equivalence. -/
theorem SmoothSurfaceEquiv.comap_complexHomologicalOrientation
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (f : SmoothSurfaceEquiv R S)
    (hf : PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas f.toHomeomorph) :
    let := R.t2Space
    let := S.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    S.complexHomologicalOrientation.comap f.toHomeomorph.isOpenEmbedding =
      R.complexHomologicalOrientation := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  change S.complexHomologicalOrientation.comap f.toHomeomorph.isOpenEmbedding =
    R.complexHomologicalOrientation
  ext x : 1
  apply (f.toHomeomorph.isOpenEmbedding.localOrientationEquiv x 2).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  apply Subtype.ext
  symm
  let φ := chartAt ℂ x
  let χ := chartAt ℂ (f.toHomeomorph x)
  have hx : φ x ∈ riemannChartMapDomain φ f.toHomeomorph χ := by
    refine ⟨φ.map_source (mem_chart_source ℂ x), ?_⟩
    change f.toHomeomorph (φ.symm (φ x)) ∈ χ.source
    rw [φ.left_inv (mem_chart_source ℂ x)]
    exact mem_chart_source ℂ (f.toHomeomorph x)
  have hd : DifferentiableAt ℝ (riemannChartMap φ f.toHomeomorph χ) (φ x) :=
    ((SmoothSurfaceEquiv.chartMap_contDiffOn_real f φ (chart_mem_atlas ℂ x) χ
      (chart_mem_atlas ℂ (f.toHomeomorph x))).differentiableOn one_ne_zero).differentiableAt
        ((riemannChartMapDomain_isOpen φ f.toHomeomorph χ f.toHomeomorph.continuous).mem_nhds hx)
  have hp : 0 < (fderiv ℝ (riemannChartMap φ f.toHomeomorph χ) (φ x)).det :=
    hf φ (chart_mem_atlas ℂ x) χ (chart_mem_atlas ℂ (f.toHomeomorph x)) (φ x) hx
  have hder : HasFDerivAt (χ ∘ f.toHomeomorph ∘ φ.symm)
      (fderiv ℝ (riemannChartMap φ f.toHomeomorph χ) (φ x)) (φ x) := hd.hasFDerivAt
  have hm := φ.localHomologyMap_restrict_localOrientationOfOrientedChart
    Complex.basisOneI.orientation Complex.finrank_real_complex χ
    (ContinuousMap.ofClass f.toHomeomorph) (mem_chart_source ℂ x)
    (mem_chart_source ℂ (f.toHomeomorph x)) isOpen_univ (mem_univ x)
    (fun _ _ h => f.toHomeomorph.injective h) hder hp.ne'
  rw [sign_pos hp, SignType.coe_one, one_smul] at hm
  rw [← R.complexHomologicalOrientation_apply x,
    ← S.complexHomologicalOrientation_apply (f.toHomeomorph x)] at hm
  have hi := isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    (⟨x, mem_univ x⟩ : (univ : Set X)) (R.complexHomologicalOrientation x)
      (fun _ h => Subtype.ext h)
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom, ← hi,
    ← ConcreteCategory.comp_apply, localHomologyMap_comp]
  exact hm

end LowDimensionalTopology.Geometry.Teichmuller
