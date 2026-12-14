module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCurvatureReality
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCurvatureTraces

/-!
# The original finite Kähler curvature contract

The original real Koszul connection, its curvature, and its real traces
satisfy every clause of the registered comparison. Each component below
is derived from the same smooth positive closed metric on its open domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller

open Unproved.Teichmuller.FiniteKahlerCoordinateContract

/-- The unchanged, fully quantified classical finite-coordinate theorem.
No curvature identity or connection property is an additional premise. -/
theorem classicalFiniteKahlerCoordinateCurvature :
    ClassicalFiniteKahlerCoordinateCurvature := by
  intro n domain H hopen hH hpos hclosed
  refine ⟨contDiffOn_koszul domain H hopen hH hpos hclosed, ?_⟩
  intro x hx
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ domain := hopen.mem_nhds hx
  have hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian :=
    hmem.mono fun y hy => (hpos y hy).isHermitian
  have hmetric : DifferentiableAt ℝ (metricOperator H) x :=
    ((contDiffOn_metricOperator H domain hH).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hcurv := realCurvature_eq_mixed domain H hopen hH hpos hclosed x hx
  refine ⟨?_, ?_, ?_, ?_, hcurv, ?_, ?_, ?_, ?_⟩
  · exact fun u v => koszul_comm H x hHerm u v
  · exact fun u v w =>
      koszul_metric_compatibility_at H x (hpos x hx).isUnit hmetric hHerm u v w
  · exact fun u v =>
      koszul_complex_smul_right domain H hopen hH hpos hclosed x hx u v Complex.I
  · exact koszul_eq_gamma_sum domain H hopen hH hpos hclosed x hx
  · exact lower4_self_im_zero domain H hopen hH hpos hclosed x hx
  · intro v
    exact ⟨ricciQ_im_zero domain H hopen hH hpos hclosed x hx v,
      realRicci_self_of_componentFormula H x hcurv v⟩
  · exact ⟨bookScalar_im_zero domain H hopen hH hpos hclosed x hx,
      realScalar_of_componentFormula H x hcurv (hpos x hx).isHermitian⟩
  · intro v _
    exact holomorphicPlane_quotient domain H hopen hH hpos hclosed x hx v

end LowDimensionalTopology.Geometry.Teichmuller
