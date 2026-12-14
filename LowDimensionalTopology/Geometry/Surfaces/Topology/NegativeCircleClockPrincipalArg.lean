/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.Circle.MapDegree

/-! A genuine negative circle homeomorphism reverses the local principal
argument after the actual target anchor rotation. The same global circle
lift supplies the quantitative local neighborhood and both strict signs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology ContinuousMap
open scoped Real

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A negative circle homeomorphism genuinely reverses the local
principal angle after rotating its actual image of `1` back to `1`. -/
theorem negative_circle_clock_arg_germ
    (h : Circle ≃ₜ Circle) (hneg : Homeomorph.circleOrientationHom h = -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, |θ| < δ →
      let w : Circle := (h 1)⁻¹ * h (Circle.exp θ)
      |Complex.arg (w : ℂ)| < Real.pi ∧
        (0 < Complex.arg (w : ℂ) ↔ θ < 0) ∧
        (Complex.arg (w : ℂ) < 0 ↔ 0 < θ) := by
  obtain ⟨L, hL⟩ := (h : C(Circle, Circle)).exists_isCircleLift
  have hanti : StrictAnti L := (h.circleOrientationHom_eq_neg_one_iff_strictAnti hL).1 hneg
  have hc : Continuous (fun θ : ℝ => L θ - L 0) := hL.continuous.sub continuous_const
  have hn : ∀ᶠ θ : ℝ in 𝓝 0, |L θ - L 0| < Real.pi := by
    have hp : |L 0 - L 0| < Real.pi := by simpa using Real.pi_pos
    exact (hc.abs.tendsto 0).eventually (gt_mem_nhds hp)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ
  have hd : |L θ - L 0| < Real.pi := hb (by simpa [Metric.mem_ball, Real.dist_eq] using hθ)
  have he : Circle.exp (L θ - L 0) = (h 1)⁻¹ * h (Circle.exp θ) := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hL.exp_eq, hL.exp_eq,
      Circle.exp_zero]
    exact mul_comm _ _
  have harg : Complex.arg (((h 1)⁻¹ * h (Circle.exp θ) : Circle) : ℂ) = L θ - L 0 := by
    rw [← he]
    exact Circle.arg_exp (abs_lt.mp hd).1 (abs_lt.mp hd).2.le
  dsimp only
  rw [harg]
  refine ⟨hd, ?_, ?_⟩
  · rw [sub_pos, hanti.lt_iff_gt]
  · rw [sub_neg, hanti.lt_iff_gt]

end LowDimensionalTopology.Geometry.Surfaces
