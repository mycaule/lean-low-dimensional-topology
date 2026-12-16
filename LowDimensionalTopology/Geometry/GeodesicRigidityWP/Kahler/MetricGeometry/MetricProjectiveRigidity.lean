module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ProjectiveRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.ProjectivePotential
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.GeodesicPreservation

@[expose] public section

/-!
# Metric projective rigidity without an assumed potential

The determinant potential is constructed from the two actual metrics by
`ProjectivePotential.exists_smooth_potential`. The final theorem also
derives the pure trace connection relation from preservation of actual
local unparameterized geodesics. Neither a potential nor a connection
relation is an extra assumption of that theorem.
-/

noncomputable section

open Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Strict negative Kähler curvature forces the pure trace one-form to
vanish. Exactness of that one-form follows from the two actual metrics. -/
theorem psi_eq_zero_of_pureTrace
    (g h : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (hneg : HasStrictlyNegativeSectionalCurvature g)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : SinyukovReduction.HasPureTraceDifference g h ψ) :
    ∀ p, ψ p = 0 := by
  obtain ⟨φ, hφ, hpotential⟩ := ProjectivePotential.exists_smooth_potential g h ψ htrace
  exact psi_eq_zero_of_pureTrace_and_potential
    g h hdim J hJ hneg φ ψ htrace hφ hpotential

/-- The same-manifold metric rigidity conclusion from the pure trace
connection relation alone. The global potential is proved to exist. -/
theorem homothetic_of_pureTrace
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (hneg : HasStrictlyNegativeSectionalCurvature g)
    (ψ : (p : M) → TangentSpace I p →ₗ[ℝ] ℝ)
    (htrace : SinyukovReduction.HasPureTraceDifference g h ψ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c * g.inner p v w := by
  obtain ⟨φ, hφ, hpotential⟩ := ProjectivePotential.exists_smooth_potential g h ψ htrace
  exact homothetic_of_pureTrace_and_potential
    g h hdim J hJ hneg φ ψ htrace hφ hpotential

/-- Same-manifold projective rigidity: actual local preservation of
unparameterized geodesics of a strictly negatively curved Kähler metric
forces one global positive homothety factor.

The pure trace relation, the global potential, and arbitrary-initial-data
local geodesic existence are proved by the preceding geometric bridges. -/
theorem homothetic_of_preservesUnparameterizedGeodesics
    [I.Boundaryless] [ConnectedSpace M]
    (g h : SmoothRiemannianMetric I M)
    (hdim : 2 < Module.finrank ℝ E)
    (J : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hJ : IsKahlerMetric g J)
    (hneg : HasStrictlyNegativeSectionalCurvature g)
    (hpres : Projective.PreservesUnparameterizedGeodesics g h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : M) (v w : TangentSpace I p),
      h.inner p v w = c * g.inner p v w := by
  obtain ⟨ψ, htrace⟩ := hpres.exists_pureTrace
  exact homothetic_of_pureTrace g h hdim J hJ hneg ψ htrace

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
