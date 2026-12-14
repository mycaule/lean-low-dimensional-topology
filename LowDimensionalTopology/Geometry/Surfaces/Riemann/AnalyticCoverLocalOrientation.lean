/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.ComplexHomologicalOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticCoverDescent

/-! Actual analytic local covering sheets preserve the canonical complex
local homology generators. The covering itself need not be globally injective;
the original point and its actual open sheet are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- On any actual injective open sheet, an analytic local homeomorphism
transports the original complex local orientation to the target one. -/
theorem analyticLocalHomeomorph_restrict_localOrientation
    {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (R : RiemannSurface E) (S : RiemannSurface X) {p : E → X}
    (hp : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas p)
    (hpl : IsLocalHomeomorph p) {U : Set E} (hU : IsOpen U)
    (hj : IsOpenEmbedding (fun u : U => p u.val)) (x : U) :
    let := R.t2Space
    let := S.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    hj.localOrientationEquiv x 2
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv x 2).symm
        (R.complexHomologicalOrientation x.val)) = S.complexHomologicalOrientation (p x.val) := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let φ := chartAt ℂ x.val
  let χ := chartAt ℂ (p x.val)
  have hx : φ x.val ∈ riemannChartMapDomain φ p χ := by
    refine ⟨φ.map_source (mem_chart_source ℂ x.val), ?_⟩
    change p (φ.symm (φ x.val)) ∈ χ.source
    rw [φ.left_inv (mem_chart_source ℂ x.val)]
    exact mem_chart_source ℂ (p x.val)
  have hd : DifferentiableAt ℝ (riemannChartMap φ p χ) (φ x.val) :=
    ((hp.2 φ (chart_mem_atlas ℂ x.val) χ (chart_mem_atlas ℂ (p x.val))) _ hx).differentiableAt.restrictScalars ℝ
  have hpos : 0 < (fderiv ℝ (riemannChartMap φ p χ) (φ x.val)).det :=
    analyticLocalHomeomorph_preservesComplexOrientation hp hpl φ (chart_mem_atlas ℂ x.val)
      χ (chart_mem_atlas ℂ (p x.val)) (φ x.val) hx
  have hm := φ.localHomologyMap_restrict_localOrientationOfOrientedChart
    Complex.basisOneI.orientation Complex.finrank_real_complex χ ⟨p, hp.continuous⟩
    (mem_chart_source ℂ x.val) (mem_chart_source ℂ (p x.val)) hU x.property
    (fun z hz heq => congrArg Subtype.val (hj.injective (a₁ := ⟨z, hz⟩) (a₂ := x) heq))
    hd.hasFDerivAt hpos.ne'
  rw [sign_pos hpos, SignType.coe_one, one_smul] at hm
  rw [← R.complexHomologicalOrientation_apply x.val,
    ← S.complexHomologicalOrientation_apply (p x.val)] at hm
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact hm

end LowDimensionalTopology.Geometry.Surfaces
