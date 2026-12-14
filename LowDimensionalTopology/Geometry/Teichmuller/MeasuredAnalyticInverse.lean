module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredNaturalChartData
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Recover an analytic germ from its analytic composition with a local coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured

theorem analyticAt_of_comp_coordinate {f N G : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hN : AnalyticAt ℂ N (f z)) (hN' : deriv N (f z) ≠ 0)
    (hG : AnalyticAt ℂ G z) (heq : ∀ᶠ w in 𝓝 z, N (f w) = G w) :
    AnalyticAt ℂ f z := by
  let L := hN.hasStrictDerivAt.localInverse N (deriv N (f z)) (f z) hN'
  have hL : AnalyticAt ℂ L (G z) := by
    rw [← heq.self_of_nhds]
    exact hN.analyticAt_localInverse hN'
  have ha := hL.comp hG
  apply ha.congr
  filter_upwards [hf.eventually (hN.hasStrictDerivAt.eventually_left_inverse hN'), heq]
    with w hw hew
  change L (G w) = f w
  rw [← hew]
  exact hw

end LowDimensionalTopology.Geometry.Teichmuller.Measured
