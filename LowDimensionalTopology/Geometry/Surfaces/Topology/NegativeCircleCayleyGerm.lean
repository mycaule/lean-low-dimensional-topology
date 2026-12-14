/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.UnitCircleCayleyChart
public import LowDimensionalTopology.Geometry.Surfaces.Topology.NegativeCircleClockPrincipalArg

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Surfaces

def circleCayleyCoordinateMap (F : ℂ → ℂ) (h : Circle ≃ₜ Circle) (z : ℂ) : ℂ :=
  unitCircleCayleyChart ((((h 1)⁻¹ : Circle) : ℂ) * (F (unitCircleCayleyChart.symm z)))

set_option backward.isDefEq.respectTransparency false in
/-- A negative actual circle restriction reverses the axis in genuine
Cayley coordinates on a neighborhood of the actual anchor. The boundary
square is pointwise for the same given ambient map. -/
theorem negative_circle_restriction_locally_reverses_axis
    (F : ℂ → ℂ) (h : Circle ≃ₜ Circle)
    (hcircle : ∀ᶠ v : Circle in 𝓝 1, F (v : ℂ) = (h v : ℂ))
    (hneg : Homeomorph.circleOrientationHom h = -1) :
    ∀ᶠ z : ℂ in 𝓝 0, z.re = 0 →
      ((0 < z.im → (circleCayleyCoordinateMap F h z).im < 0) ∧
        (z.im < 0 → 0 < (circleCayleyCoordinateMap F h z).im)) := by
  obtain ⟨δ, hδ, hd⟩ := negative_circle_clock_arg_germ h hneg
  let θ : ℂ → ℝ := fun z => Complex.arg (unitCircleCayleyChart.symm z)
  have hzeroTarget : (0 : ℂ) ∈ unitCircleCayleyChart.target := by simp
  have hθzero : θ 0 = 0 := by simp [θ]
  have hθcont : ContinuousAt θ 0 := by
    have ha : ContinuousAt Complex.arg (unitCircleCayleyChart.symm 0) :=
      Complex.continuousAt_arg (by simp)
    exact ha.comp (unitCircleCayleyChart.symm.continuousAt hzeroTarget)
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, |θ z| < min δ Real.pi := by
    have hp : |θ 0| < min δ Real.pi := by rw [hθzero, abs_zero]; exact lt_min hδ Real.pi_pos
    exact (hθcont.abs.tendsto).eventually (gt_mem_nhds hp)
  have hcircle' : ∀ᶠ w : ℂ in 𝓝 1, ∀ v : Circle, (v : ℂ) = w → F w = (h v : ℂ) := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hcircle
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hε] with w hw v hv
    have hvc : v ∈ Metric.ball (1 : Circle) ε := by
      change dist (v : ℂ) (1 : ℂ) < ε
      rwa [hv]
    have hh := hb hvc
    change F (v : ℂ) = (h v : ℂ) at hh
    rwa [hv] at hh
  have hTinv : Tendsto unitCircleCayleyChart.symm (𝓝 0) (𝓝 (1 : ℂ)) := by
    simpa using (unitCircleCayleyChart.symm.continuousAt hzeroTarget).tendsto
  have hlocal := hTinv.eventually hcircle'
  filter_upwards [hsmall, unitCircleCayleyChart.open_target.mem_nhds hzeroTarget, hlocal]
    with z hz hzt hlocalz haxis
  have hθδ : |θ z| < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hθπ : |θ z| < Real.pi := lt_of_lt_of_le hz (min_le_right _ _)
  have hθint : θ z ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp hθπ
  have hinv : unitCircleCayleyChart.symm z ∈ unitCircleCayleyChart.source :=
    unitCircleCayleyChart.map_target hzt
  have hn : ‖unitCircleCayleyChart.symm z‖ = 1 := by
    apply (unitCircleCayleyChart_re_eq_zero_iff _ hinv).mp
    rw [unitCircleCayleyChart.right_inv hzt]
    exact haxis
  let v : Circle := ⟨unitCircleCayleyChart.symm z, mem_sphere_zero_iff_norm.mpr hn⟩
  have he : Circle.exp (θ z) = v := Circle.exp_arg v
  have hT : unitCircleCayleyChart (Circle.exp (θ z) : ℂ) = z := by
    rw [he]
    exact unitCircleCayleyChart.right_inv hzt
  let w : Circle := (h 1)⁻¹ * h v
  have hg : circleCayleyCoordinateMap F h z = unitCircleCayleyChart (w : ℂ) := by
    change unitCircleCayleyChart ((((h 1)⁻¹ : Circle) : ℂ) * F (v : ℂ)) = _
    rw [hlocalz v rfl]
    rfl
  have hw := hd (θ z) hθδ
  rw [he] at hw
  change |Complex.arg (w : ℂ)| < Real.pi ∧
    (0 < Complex.arg (w : ℂ) ↔ θ z < 0) ∧
    (Complex.arg (w : ℂ) < 0 ↔ 0 < θ z) at hw
  have hwint : Complex.arg (w : ℂ) ∈ Ioo (-Real.pi) Real.pi := abs_lt.mp hw.1
  constructor
  · intro hzi
    have hp : 0 < θ z := (unitCircleCayleyChart_exp_im_pos_iff _ hθint).mp (hT.symm ▸ hzi)
    have hh := (unitCircleCayleyChart_exp_im_neg_iff _ hwint).mpr (hw.2.2.mpr hp)
    rw [Circle.exp_arg] at hh
    rwa [hg]
  · intro hzi
    have hp : θ z < 0 := (unitCircleCayleyChart_exp_im_neg_iff _ hθint).mp (hT.symm ▸ hzi)
    have hh := (unitCircleCayleyChart_exp_im_pos_iff _ hwint).mpr (hw.2.1.mpr hp)
    rw [Circle.exp_arg] at hh
    rwa [hg]

/-- The whole-circle square is a special case of the actual local germ. -/
theorem negative_circle_restriction_eventually_reverses_axis
    (F : ℂ → ℂ) (h : Circle ≃ₜ Circle)
    (hcircle : ∀ v : Circle, F (v : ℂ) = (h v : ℂ))
    (hneg : Homeomorph.circleOrientationHom h = -1) :
    ∀ᶠ z : ℂ in 𝓝 0, z.re = 0 →
      ((0 < z.im → (circleCayleyCoordinateMap F h z).im < 0) ∧
        (z.im < 0 → 0 < (circleCayleyCoordinateMap F h z).im)) :=
  negative_circle_restriction_locally_reverses_axis F h (Filter.Eventually.of_forall hcircle) hneg

end LowDimensionalTopology.Geometry.Surfaces
