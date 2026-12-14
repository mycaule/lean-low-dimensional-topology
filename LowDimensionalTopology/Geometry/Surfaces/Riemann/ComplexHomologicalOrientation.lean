/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SmoothBeltrami
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-! The actual holomorphic transition maps orient the original complex
surface. Their positive real Jacobians give chart signs one, and the
proved smooth-to-homological comparison supplies the actual consistent
local homology generators, with no orientation certificate as an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- Every preferred complex chart has positive sign for the standard
orientation of the complex plane, since all original transitions are holomorphic. -/
def RiemannAtlas.complexOrientationLift {X : Type} [TopologicalSpace X] (A : RiemannAtlas X) :
    let := A.toChartedSpace
    TauCeti.Manifold.OrientationLift 𝓘(ℝ, ℂ) X (Fin 2) := by
  let := A.toChartedSpace
  refine {
    modelOrientation := Complex.basisOneI.orientation
    card_eq := by simp
    sign := fun _ _ => 1
    locallyConstant_sign := fun _ => IsLocallyConstant.const 1
    compatible := ?_ }
  intro a b x hax hbx
  have hx : (chartAt ℂ a) x ∈ riemannChartMapDomain (chartAt ℂ a) id (chartAt ℂ b) := by
    refine ⟨(chartAt ℂ a).map_source hax, ?_⟩
    change (chartAt ℂ a).symm ((chartAt ℂ a) x) ∈ (chartAt ℂ b).source
    rw [(chartAt ℂ a).left_inv hax]
    exact hbx
  have hp := preservesComplexOrientation_id A (chartAt ℂ a) (chart_mem_atlas ℂ a)
    (chartAt ℂ b) (chart_mem_atlas ℂ b) ((chartAt ℂ a) x) hx
  simpa only [Units.val_one, Int.cast_one, one_mul, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, fderivWithin_univ, realJacobian, riemannChartMap,
    ContinuousLinearMap.det] using hp

/-- The homological orientation supplied by the original complex atlas,
on the unchanged original topological and complex carrier. -/
def RiemannSurface.complexHomologicalOrientation
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    TauCeti.HomologicalOrientation X ℂ 2 := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  exact (TauCeti.Manifold.Orientation.mk R.toRiemannAtlas.complexOrientationLift).toHomologicalOrientation
    Complex.finrank_real_complex

/-- The automatic complex orientation reads as the standard oriented
generator in the actual preferred complex chart at every point. -/
theorem RiemannSurface.complexHomologicalOrientation_apply
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X) (x : X) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    R.complexHomologicalOrientation x = (chartAt ℂ x).localOrientationOfOrientedChart
      (mem_chart_source ℂ x) Complex.basisOneI.orientation Complex.finrank_real_complex := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let : IsManifold 𝓘(ℝ, ℂ) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  change (TauCeti.Manifold.Orientation.mk R.toRiemannAtlas.complexOrientationLift).toHomologicalOrientation
    Complex.finrank_real_complex x = _
  rw [TauCeti.Manifold.Orientation.toHomologicalOrientation_apply,
    TauCeti.localOrientationOfManifoldOrientation_mk,
    TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite]
  simp [RiemannAtlas.complexOrientationLift]

end LowDimensionalTopology.Geometry.Surfaces
