module

/-
The geodesic naturality used here is proved in
qinz1yang/differential-geometry, commit
fd2f07fba4c6c102ba626c59153ad98da8f0d442,
DifferentialGeometry/Geometry/Geodesic/Naturality/PullbackCross.lean.
The imported upstream code is distributed under Apache-2.0; see
LowDimensionalTopology/External/DifferentialGeometry/LICENSE and NOTICE. The wrappers and
preservation equivalence below are proved against the project's fixed pins.
-/
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Pullback
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.GeodesicPreservation

@[expose] public section

/-!
# Geodesic preservation and the actual pullback metric

The preservation hypothesis concerns local smooth geodesics and smooth regular
changes of parameter. Pullback naturality of the genuine geodesic equation
then identifies this hypothesis with the two-metric condition on the source.
-/

noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [I.Boundaryless]

/-- The actual geodesic equation is preserved in both directions by a
smooth diffeomorphism when the source carries the pullback metric. -/
theorem hasGeodesicEquationAt_pullback_iff
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (γ : ℝ → M) (t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) :
    HasGeodesicEquationAt (pulledBackMetric g Φ) γ t ↔
      HasGeodesicEquationAt g ((Φ : M → N) ∘ γ) t := by
  let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let : IsManifold I (∞ + 1) N := by simpa using (inferInstance : IsManifold I ∞ N)
  constructor
  · intro hgeo
    apply geoEq_mapCrossAt g Φ γ t hγ
    simpa only [DifferentialGeometry.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
      using hgeo
  · intro hgeo
    have h := geoEq_of_mapCrossAt g Φ γ t hγ hgeo
    simpa only [DifferentialGeometry.Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using h

/-- The same equivalence along a neighborhood of the parameter, for an
actually smooth curve on that neighborhood. -/
theorem eventually_hasGeodesicEquation_pullback_iff
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N)
    (γ : ℝ → M) (t : ℝ)
    (hγ : ∀ᶠ s in nhds t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s) :
    (∀ᶠ s in nhds t, HasGeodesicEquationAt (pulledBackMetric g Φ) γ s) ↔
    (∀ᶠ s in nhds t, HasGeodesicEquationAt g ((Φ : M → N) ∘ γ) s) := by
  constructor
  · intro hgeo
    filter_upwards [hγ, hgeo] with s hs hgs
    exact (hasGeodesicEquationAt_pullback_iff g Φ γ s hs).mp hgs
  · intro hgeo
    filter_upwards [hγ, hgeo] with s hs hgs
    exact (hasGeodesicEquationAt_pullback_iff g Φ γ s hs).mpr hgs

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective

open DifferentialGeometry.Integral.Measure

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [I.Boundaryless]

/-- The original geometric hypothesis: the image of every nonconstant smooth
local affine geodesic is a geodesic after a smooth regular reparametrization.
Only preservation from the source to the target is required. -/
def PreservesUnparameterizedGeodesicsAlong
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (Φ : M ≃ₘ⟮I, I⟯ N) : Prop :=
  ∀ (γ : ℝ → M) (t : ℝ),
    (∀ᶠ x in nhds t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ x) →
    (∀ᶠ x in nhds t, HasGeodesicEquationAt g γ x) →
    deriv (chartLocalCurve (I := I) γ t) t ≠ 0 →
    ∃ θ : ℝ → ℝ,
      θ t = t ∧ (∀ᶠ x in nhds t, ContDiffAt ℝ ∞ θ x) ∧ deriv θ t ≠ 0 ∧
      ∀ᶠ x in nhds t, HasGeodesicEquationAt h (((Φ : M → N) ∘ γ) ∘ θ) x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- Smooth germs compose under a smooth reparametrization fixing the base time. -/
theorem eventually_contMDiffAt_comp_reparametrization
    {γ : ℝ → M} {θ : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ x in nhds t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ x)
    (hθ : ∀ᶠ x in nhds t, ContDiffAt ℝ ∞ θ x)
    (hθt : θ t = t) :
    ∀ᶠ x in nhds t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (γ ∘ θ) x := by
  have hθcont : ContinuousAt θ t := (Filter.Eventually.self_of_nhds hθ).continuousAt
  have hθtend : Filter.Tendsto θ (nhds t) (nhds t) := by
    simpa only [hθt] using hθcont.tendsto
  filter_upwards [hθ, hθtend.eventually hγ] with x hθx hγx
  exact hγx.comp x (contMDiffAt_iff_contDiffAt.mpr hθx)

/-- Actual pullback naturality identifies preservation under a diffeomorphism
with the corresponding two-metric condition on its source manifold. -/
theorem preservesUnparameterizedGeodesicsAlong_iff_pullback
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    PreservesUnparameterizedGeodesicsAlong g h Φ ↔
      PreservesUnparameterizedGeodesics g (MetricGeometry.pulledBackMetric h Φ) := by
  constructor
  · intro hΦ γ t hγ hgeo hreg
    obtain ⟨θ, hθt, hθ, hθreg, hθgeo⟩ := hΦ γ t hγ hgeo hreg
    refine ⟨θ, hθt, hθ, hθreg, ?_⟩
    exact (MetricGeometry.eventually_hasGeodesicEquation_pullback_iff h Φ (γ ∘ θ) t
      (eventually_contMDiffAt_comp_reparametrization hγ hθ hθt)).mpr hθgeo
  · intro hΦ γ t hγ hgeo hreg
    obtain ⟨θ, hθt, hθ, hθreg, hθgeo⟩ := hΦ γ t hγ hgeo hreg
    refine ⟨θ, hθt, hθ, hθreg, ?_⟩
    exact (MetricGeometry.eventually_hasGeodesicEquation_pullback_iff h Φ (γ ∘ θ) t
      (eventually_contMDiffAt_comp_reparametrization hγ hθ hθt)).mp hθgeo

/-- Transport the original preservation hypothesis to the source manifold. -/
theorem PreservesUnparameterizedGeodesicsAlong.to_pullback
    {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I N}
    {Φ : M ≃ₘ⟮I, I⟯ N} (hΦ : PreservesUnparameterizedGeodesicsAlong g h Φ) :
    PreservesUnparameterizedGeodesics g (MetricGeometry.pulledBackMetric h Φ) :=
  (preservesUnparameterizedGeodesicsAlong_iff_pullback g h Φ).mp hΦ

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective
