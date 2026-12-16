module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.FiniteType
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.AffineRigidity

/-!
# Literature inputs on WP curvature

Only the first statement is needed for the two main theorems. The second
is used to verify the scalar-curvature comparison in complexity one.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff
open LowDimensionalTopology.Geometry.GeodesicRigidityWP
open LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

namespace LowDimensionalTopology.Unproved.GeodesicRigidityWP

/-- Wolpert, Understanding Weil–Petersson curvature, section 2 after Definition 1.
The sectional curvature here includes all real planes. -/
def WolpertCurvature {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]
    {g n : ℕ} (W : WP E T g n) : Prop :=
  (∃ J, IsKahlerMetric W.metric J) ∧ HasStrictlyNegativeCurvature W.metric

/-- Weng (2001), Appendix, p. 280, specialised to complex dimension one.
Every real two-plane in this case is the whole complex line. We only use
the upper bound on the punctured torus, without specifying its value. -/
def WengTorusBound {T : Type*} [MetricSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℝ, ℂ) ∞ T] (W : WP ℂ T 1 1) : Prop :=
  ∃ k : ℝ, k < 0 ∧ ∀ p (x y : TangentSpace 𝓘(ℝ, ℂ) p),
    x ≠ 0 → y ≠ 0 → W.metric.inner p x y = 0 → sectionalCurvatureAt W.metric p x y ≤ k

end LowDimensionalTopology.Unproved.GeodesicRigidityWP
