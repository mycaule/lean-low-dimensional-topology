module

public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Geodesic.Chart.Regularity

@[expose] public section

set_option autoImplicit false

open Bundle Manifold Filter Set
open scoped Manifold Topology ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E]

/-- Actual local geodesic initial data obtained from the metric geodesic spray.
This wrapper combines the verified source APIs; it assumes neither existence
of a geodesic nor the projected initial-velocity equation. -/
theorem exists_geodesic_initial_data
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    ∃ γ : ℝ → M,
      γ 0 = p ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) ∧
      HasGeodesicEquationAt g γ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasGeodesicEquationAt g γ t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := by
  obtain ⟨γ, f, hfzero, hγf, hγzero, hf, hγ⟩ :=
    exists_geodesic_with_initial_velocity_at g p v
  have hsrc : (f 0).proj ∈ (chartAt H p).source := by
    rw [hfzero]
    exact mem_chart_source H p
  have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := by
    rw [hγf]
    exact (Bundle.mdifferentiable_proj (IB := I) (F := E) (TangentSpace I)).mdifferentiableAt.comp
      0 hf.hasMFDerivAt.mdifferentiableAt
  have hvelocity : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) := by
    have hproj := IsMIntegralCurveAt.mfderiv_proj_one hf hsrc
    rw [hγf]
    exact hproj.trans (congrArg (fun z : TangentBundle I M => (z.snd : E)) hfzero)
  have hflow : ∀ᶠ t in 𝓝 (0 : ℝ), IsMIntegralCurveAt f
      (geodesicVectorFieldChart g p) t :=
    eventually_eventually_nhds.mpr hf
  have hbase : ContinuousAt (fun t => (f t).proj) 0 :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hf.continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), HasGeodesicEquationAt g γ t := by
    filter_upwards [hflow,
      hbase.preimage_mem_nhds ((chartAt H p).open_source.mem_nhds hsrc)] with t ht hsource
    have hgt : IsGeodesicAt g γ t :=
      ⟨p, f, (by intro s; rw [hγf]; rfl), hsource, ht⟩
    exact hgt.hasGeodesicEquationAt g
  have hmdiffnear : ∀ᶠ t in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    filter_upwards [hflow] with t ht
    rw [hγf]
    exact (Bundle.mdifferentiable_proj (IB := I) (F := E) (TangentSpace I)).mdifferentiableAt.comp
      t ht.hasMFDerivAt.mdifferentiableAt
  have hcontnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt γ t :=
    hmdiffnear.mono (fun _ ht => ht.continuousAt)
  have hsmoothnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := by
    obtain ⟨s, hsub, hs, hs0⟩ := mem_nhds_iff.mp (hnear.and hcontnear)
    filter_upwards [hs.mem_nhds hs0] with t ht
    exact isGeodesicOn_contMDiffAt_infty g hs ht
      (fun u hu => (hsub hu).1) (fun u hu => (hsub hu).2.continuousWithinAt)
  exact ⟨γ, hγzero, hmdiff, hvelocity, hγ.hasGeodesicEquationAt g, hnear, hsmoothnear⟩


end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
