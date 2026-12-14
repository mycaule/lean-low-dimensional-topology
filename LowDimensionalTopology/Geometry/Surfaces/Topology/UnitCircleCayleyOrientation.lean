/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.UnitCircleCayleyChart
public import Mathlib.Analysis.Normed.Module.Connected
/-! The same actual Cayley map carries every original complex local
homology generator to the positive target generator. Analyticity on its
genuine punctured source supplies the sign without a supplied certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- The actual Cayley chart preserves the standard complex local
orientation at every source point. Its analyticity is proved on its genuine
punctured-plane source; no derivative or orientation certificate is supplied. -/
theorem unitCircleCayleyChart_localOrientation
    (x : unitCircleCayleyChart.source) :
    unitCircleCayleyChart.isOpenEmbedding_restrict.localOrientationEquiv x 2
      ((unitCircleCayleyChart.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv x 2).symm
        (complexStandardLocalOrientation x.val)) =
      complexStandardLocalOrientation (unitCircleCayleyChart x.val) := by
  let U : TopologicalSpace.Opens ℂ := ⟨unitCircleCayleyChart.source, unitCircleCayleyChart.open_source⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp (by
    change IsConnected {z : ℂ | z ≠ -1}
    have he : ({z : ℂ | z ≠ -1} : Set ℂ) = {(-1 : ℂ)}ᶜ := by ext z; simp
    rw [he]
    exact isConnected_compl_singleton_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ) (-1 : ℂ))
  let S := RiemannSurface.ofManifold U
  have hia : RiemannAnalyticMap S.toRiemannAtlas complexPlaneRiemannSurface.toRiemannAtlas
      (Subtype.val : U → ℂ) :=
    riemannAnalyticMap_of_contMDiff_ofManifold (contMDiff_subtype_val (n := ω))
  have hca : RiemannAnalyticMap S.toRiemannAtlas complexPlaneRiemannSurface.toRiemannAtlas
      (fun z : U => unitCircleCayleyChart z.val) := by
    have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
        (fun z : U => (z.val - 1) / (z.val + 1)) :=
      ((contMDiff_subtype_val (n := ω)).sub contMDiff_const).div₀
        ((contMDiff_subtype_val (n := ω)).add contMDiff_const)
        (fun z => unitCayley_den z.val z.property)
    exact riemannAnalyticMap_of_contMDiff_ofManifold hc
  have hi : IsOpenEmbedding (Subtype.val : U → ℂ) := U.isOpen.isOpenEmbedding_subtypeVal
  have hc : IsOpenEmbedding (fun z : U => unitCircleCayleyChart z.val) :=
    unitCircleCayleyChart.isOpenEmbedding_restrict
  have hio := analyticOpenEmbedding_localOrientation_complex S complexPlaneRiemannSurface
    Subtype.val hia hi x
  have hco := analyticOpenEmbedding_localOrientation_complex S complexPlaneRiemannSurface
    (fun z : U => unitCircleCayleyChart z.val) hca hc x
  have hstandard (z : ℂ) : complexPlaneRiemannSurface.complexHomologicalOrientation z =
      complexStandardLocalOrientation z := by
    let := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
    rw [complexPlaneRiemannSurface.complexHomologicalOrientation_apply]
    have he : chartAt ℂ z = OpenPartialHomeomorph.refl ℂ := chart_mem_atlas ℂ z
    simp only [he, complexStandardLocalOrientation]
  rw [hstandard] at hio hco
  change hc.localOrientationEquiv x 2
    ((hi.localOrientationEquiv x 2).symm (complexStandardLocalOrientation x.val)) = _
  rw [← hio, Equiv.symm_apply_apply]
  exact hco

end LowDimensionalTopology.Geometry.Surfaces
