module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.MetricProjectiveRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.GeodesicPullback

@[expose] public section

/-!
# Projective rigidity of strictly negatively curved Kähler metrics

This proves Theorem A (`thm:projective-rigidity`) in
`docs/geodesic-rigidity-WP/main-20261215.tex`.
The geodesic hypothesis is stated directly for the image under the given
diffeomorphism of each nonconstant local smooth affine geodesic.
Only germs of curves are required; no metric completeness is assumed.

The proof constructs the pullback metric, derives the pure trace connection
relation from actual local geodesic existence, constructs the determinant
potential, and proves the Sinyukov/Kähler rigidity chain. The target carries
an arbitrary smooth positive-definite metric.
-/

noncomputable section

open Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N]

/-- Strictly negative sectional curvature Kähler projective rigidity.

Both manifolds have the same finite real model dimension greater than two.
The conclusion is the pointwise tensor identity `F* g₂ = c g₁`, with one
positive real constant `c` on the entire source manifold. Only the source
has a Kähler structure. -/
theorem projective_rigidity
    (g₁ : SmoothRiemannianMetric I M)
    (g₂ : SmoothRiemannianMetric I N)
    (J₁ : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hK₁ : MetricGeometry.IsKahlerMetric g₁ J₁)
    (hdim : 2 < Module.finrank ℝ E)
    (hneg : MetricGeometry.HasStrictlyNegativeCurvature g₁)
    (F : M ≃ₘ⟮I, I⟯ N)
    (hF : Projective.PreservesUnparameterizedGeodesicsAlong g₁ g₂ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : M) (v w : TangentSpace I p),
      g₂.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
        c * g₁.inner p v w := by
  let : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_trans (by decide : 0 < 2) hdim)⟩
  have hnegative : MetricGeometry.HasStrictlyNegativeSectionalCurvature g₁ :=
    (MetricGeometry.hasStrictlyNegativeCurvature_iff g₁).mp hneg
  obtain ⟨c, hc, hmetric⟩ :=
    MetricGeometry.homothetic_of_preservesUnparameterizedGeodesics
      g₁ (MetricGeometry.pulledBackMetric g₂ F) hdim J₁ hK₁ hnegative hF.to_pullback
  exact ⟨c, hc, (MetricGeometry.pullback_homothety_iff g₁ g₂ F c).mp hmetric⟩

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler
