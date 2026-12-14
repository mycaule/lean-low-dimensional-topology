/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareHalfPlaneAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlasCoverGerms
public import LowDimensionalTopology.Geometry.Teichmuller.LocalDiscDensityIsometryGerm

/-! Each actual native covering transition to a raw hyperbolic chart is
locally a real SL action. The local map, its domain, and its metric law
are produced from the same native cover and the actual raw atlas. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- The finite inverse Cayley chart retains the same native disk point. -/
theorem discFiniteChart_symm_cayley (z : ℍ) :
    discFiniteChart.symm (cayleyFormula z) = originalSLDiscCoordinate z := by
  have hc : (cayleyHomeomorph z : ℂ) = cayleyFormula z := rfl
  rw [← hc, ← halfPlaneDiscChart_apply]
  change discFiniteChart.symm (discFiniteChart (originalSLDiscCoordinate z)) = _
  exact discFiniteChart.left_inv (discFiniteChart_source.symm ▸ mem_univ _)


/-- The inverse native sheet, evaluated in Cayley coordinates, is the
same actual half-plane covering projection. -/
theorem nativeSheetChart_symm_cayley {R : RiemannSurface X}
    (N : HyperbolicSurfaceModel R) (l : OpenPartialHomeomorph extendedUnitDisc X)
    (hl : N.discCover = (l : extendedUnitDisc → X)) (z : ℍ) :
    (nativeSheetChart l).symm (cayleyFormula z) = N.halfPlaneCover z := by
  change l (discFiniteChart.symm (cayleyFormula z)) = N.halfPlaneCover z
  rw [discFiniteChart_symm_cayley, ← hl]
  rfl

variable (R : ClosedRiemannSurface X) {ι : Type v}
variable (T : ι → OpenPartialHomeomorph X ℍ)
variable (hcover : ∀ x : X, ∃ i, x ∈ (T i).source)
variable (ha : ∀ i (e : OriginalComplexChart R.toRiemannSurface),
  AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
variable (hSL : ∀ i j x, x ∈ (T i).source → x ∈ (T j).source →
  ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
    (T j : X → ℍ) =ᶠ[𝓝 x] fun y => A • T i y)

include hcover ha hSL in
/-- The real SL germ of every actual raw coordinate of the same native
cover is derived from the compact native metric comparison. -/
theorem native_halfPlane_cover_realSL_germ
    (N : HyperbolicSurfaceModel R.toRiemannSurface) (i : ι) (z : ℍ)
    (hz : N.halfPlaneCover z ∈ (T i).source) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => A • w := by
  obtain ⟨l, hzl, hl⟩ := N.discCover_covering.isLocalHomeomorph (originalSLDiscCoordinate z)
  let H := discCharts T
  let F := (nativeSheetChart l).symm.trans (H i)
  have hHcover : ∀ x : X, ∃ j, x ∈ (H j).source := by
    intro x
    obtain ⟨j, hj⟩ := hcover x
    exact ⟨j, by rwa [discCharts_source]⟩
  have hHa := discCharts_analytic T ha
  have hHd := discCharts_target_disc T
  have hHoverlap := discCharts_normalized_overlap T hSL
  have hFvalue (w : ℍ) : F (cayleyFormula w) = cayleyFormula (T i (N.halfPlaneCover w)) := by
    change H i ((nativeSheetChart l).symm (cayleyFormula w)) = _
    rw [nativeSheetChart_symm_cayley N l hl]
    exact discCharts_apply T i _
  have hzF : cayleyFormula z ∈ F.source := by
    change (cayleyFormula z ∈ discFiniteChart.target ∧
      discFiniteChart.symm (cayleyFormula z) ∈ l.source) ∧
        (nativeSheetChart l).symm (cayleyFormula z) ∈ (H i).source
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hh := (halfPlaneDiscChart.map_source
        (show z ∈ halfPlaneDiscChart.source by rw [halfPlaneDiscChart_source]; trivial)).1
      have hc : (cayleyHomeomorph z : ℂ) = cayleyFormula z := rfl
      simpa only [halfPlaneDiscChart_apply, hc] using hh
    · rwa [discFiniteChart_symm_cayley]
    · rw [nativeSheetChart_symm_cayley N l hl, discCharts_source]
      exact hz
  obtain ⟨A, hA⟩ := exists_realSL_cayley_germ_of_analytic_disc_density F
    (native_cover_transition_target_disc H hHd l i)
    (native_cover_transition_analytic R H hHa N l hl i)
    (native_cover_transition_density R H hHcover hHa hHd hHoverlap N l hl i) hzF
  refine ⟨A, ?_⟩
  filter_upwards [hA] with w hw
  apply cayleyHomeomorph.injective
  apply Subtype.ext
  exact (hw.trans (hFvalue w)).symm

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
