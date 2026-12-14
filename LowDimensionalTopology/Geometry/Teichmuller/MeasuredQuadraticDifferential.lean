module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRiemannAtlas
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredAtlasDifferential
public import LowDimensionalTopology.Geometry.Teichmuller.RegularAxisCharts

/-! The oriented measured atlas carries its actual nonzero holomorphic quadratic differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

theorem exists_measured_quadraticDifferential
    (hc : HasRawCharts F G)
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1) :
    let S := measuredClosedRiemannSurface hc hdc
    let := S.toRiemannAtlas.toChartedSpace
    ∃ Q : HolomorphicQuadraticDifferential S.toRiemannAtlas,
      (∀ p z, z ∈ (chartAt ℂ p).target →
        (Q : X → ℂ → ℂ) p z = rawCoefficient F G (chartAt ℂ p) z) ∧
      Q ≠ 0 ∧ ∀ p, IsRegularPoint (Q : X → ℂ → ℂ) p ↔ p ∉ F.atlas.singular := by
  let S := measuredClosedRiemannSurface hc hdc
  let := S.toRiemannAtlas.toChartedSpace
  let := S.connectedSpace
  obtain ⟨Q, hQ⟩ := exists_atlas_differential S (rawCoefficient F G)
    (fun _ he => (rawCoefficient_spec he).1.1)
    (fun _ he _ hd z hz => raw_coefficient_transition hdc he hd z hz)
  have hregular (p : X) : IsRegularPoint (Q : X → ℂ → ℂ) p ↔ p ∉ F.atlas.singular := by
    let e := chartAt ℂ p
    have he : e ∈ orientedRawCharts F G := chart_mem_atlas ℂ p
    change (Q : X → ℂ → ℂ) p (e p) ≠ 0 ↔ _
    rw [hQ p (e p) (e.map_source (mem_chart_source ℂ p))]
    exact not_congr ((rawCoefficient_spec he).1.2.1 p (mem_chart_source ℂ p))
  have hne : Q ≠ 0 := by
    intro hzero
    obtain ⟨p⟩ := (inferInstance : Nonempty X)
    let e := chartAt ℂ p
    have he : e ∈ orientedRawCharts F G := chart_mem_atlas ℂ p
    have hL : (e '' F.atlas.singular).Finite := F.atlas.singular_finite.image e
    obtain ⟨z, hzL, hze⟩ := (hL.countable.dense_compl ℂ).exists_mem_open e.open_target
      ⟨e p, e.map_source (mem_chart_source ℂ p)⟩
    have hx : e.symm z ∉ F.atlas.singular := fun hh => hzL ⟨e.symm z, hh, e.right_inv hze⟩
    have hcne : rawCoefficient F G e z ≠ 0 := by
      have hh := (rawCoefficient_spec he).1.2.1 (e.symm z) (e.map_target hze)
      rw [e.right_inv hze] at hh
      exact fun hz => hx (hh.mp hz)
    apply hcne
    rw [← hQ p z hze, hzero]
    rfl
  exact ⟨Q, hQ, hne, hregular⟩

/-- Every regular measured product chart gives a centered genuine natural
parameter of the new differential in its actual preferred complex chart. -/
theorem exists_measured_natural_parameter
    (hc : HasRawCharts F G)
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1) :
    let S := measuredClosedRiemannSurface hc hdc
    let := S.toRiemannAtlas.toChartedSpace
    ∀ (Q : HolomorphicQuadraticDifferential S.toRiemannAtlas),
      (∀ p z, z ∈ (chartAt ℂ p).target →
        (Q : X → ℂ → ℂ) p z = rawCoefficient F G (chartAt ℂ p) z) →
      ∀ p, p ∉ F.atlas.singular →
        ∃ a : OpenPartialHomeomorph ℂ ℂ,
          ∃ ha : ReadsPair F G p ((chartAt ℂ p).trans a),
          PositiveChartAt R ((chartAt ℂ p).trans a) p ha.1 ∧
          IsNaturalParameterAt (Q : X → ℂ → ℂ) p
            (fun z => a z - a (chartAt ℂ p p)) := by
  let S := measuredClosedRiemannSurface hc hdc
  let := S.toRiemannAtlas.toChartedSpace
  dsimp only
  intro Q hQ p hp
  let e := chartAt ℂ p
  have he : e ∈ orientedRawCharts F G := chart_mem_atlas ℂ p
  obtain ⟨heRaw, hePos⟩ := rawCoefficient_spec he
  obtain ⟨a, ha, haa, hasq⟩ := heRaw.2.2 p (mem_chart_source ℂ p) hp
  have hane := heRaw.natural_deriv_ne (mem_chart_source ℂ p) hp hasq
  have hpos := positiveChartAt_trans_analytic R (mem_chart_source ℂ p) ha.1.2
    (hePos.at R p (mem_chart_source ℂ p)) haa hane
  refine ⟨a, ha, hpos, haa.sub analyticAt_const, sub_self _, ?_, ?_⟩
  · simpa only [deriv_sub_const] using hane
  · filter_upwards [hasq, e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ p))]
      with z hz hze
    rw [deriv_sub_const, hz]
    exact (hQ p z hze).symm

end LowDimensionalTopology.Geometry.Teichmuller.Measured
