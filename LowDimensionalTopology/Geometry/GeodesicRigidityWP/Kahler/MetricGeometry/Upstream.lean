module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Curvature
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Equation.Basic
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Local.Existence
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Chart.Regularity
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross

@[expose] public section


/-!
# Verified differential-geometry infrastructure

The selected upstream closure is distributed under Apache-2.0, with its
original license, notice and precise source adaptations in
`LowDimensionalTopology/External/DifferentialGeometry/`. The project's Lean and mathlib pins remain
unchanged. This imports actual metrics, Levi-Civita connections, curvature,
geodesic equations and metric pullbacks, not replacement abstract axioms.
-/

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The independently defined curvature expression agrees with upstream's
actual covariant-derivative commutator, including the Lie bracket correction. -/
theorem curvatureOnFields_eq_riemannSec
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (X Y Z : (p : M) → TangentSpace I p) (p : M) :
    curvatureOnFields cov X Y Z p =
      DifferentialGeometry.Geometry.Curvature.riemannSec cov X Y Z p := rfl

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
