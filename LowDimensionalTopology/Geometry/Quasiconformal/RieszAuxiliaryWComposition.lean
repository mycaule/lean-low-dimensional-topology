module

public import LowDimensionalTopology.Geometry.Quasiconformal.RieszAuxiliaryW
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalLaplacian

/-!
# The complex chain rule for the Riesz auxiliary function

The Laplacian of `|F|^p-p/(p-1)|Re F|^p` follows from the complex chain
rule for analytic F. The trace of the term containing its second complex
derivative vanishes. The calculation includes zeros of F and p=2.
-/

@[expose] public section
noncomputable section

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The actual complex-plane chain step in the book's `W` computation,
valid also at zeros and for `p=2`. The analytic premise will be supplied by
the original Cauchy integral's already proved holomorphy calculation. -/
theorem laplacian_rieszAuxiliaryValue_comp {p : ℝ} (hp : 2 ≤ p)
    {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) :
    Laplacian.laplacian (fun w => rieszAuxiliaryValue p (F w)) z =
      ‖deriv F z‖ ^ 2 * Laplacian.laplacian (rieszAuxiliaryValue p) (F z) :=
  Auxiliary.Analysis.laplacian_comp_analyticAt
    (contDiff_two_rieszAuxiliaryValue hp).contDiffAt hF

end LowDimensionalTopology.Geometry.Quasiconformal
