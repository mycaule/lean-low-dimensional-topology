/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicOrthogonality
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual foot of a common perpendicular on the complete imaginary
axis satisfies the exact Euclidean Pythagorean equation. -/
theorem vertical_common_perpendicular_foot_im_sq
    (c r : ℝ) (hr : 0 < r) (N : HalfPlaneLine) (p : ℍ)
    (hp : (HalfPlaneLine.vertical 0).OrthogonalAt N p)
    (hK : (HalfPlaneLine.circle c r hr).Orthogonal N) :
    p.im ^ 2 = c ^ 2 - r ^ 2 := by
  have h0 := ((HalfPlaneLine.vertical 0).orthogonal_iff_coefficients N).mp ⟨p, hp⟩
  have hcircle := ((HalfPlaneLine.circle c r hr).orthogonal_iff_coefficients N).mp hK
  have hpre : p.re = 0 := hp.1
  cases N with
  | vertical d => exact h0.elim
  | circle d s hs =>
    change (0 : ℝ) = d at h0
    change (c - d) ^ 2 = r ^ 2 + s ^ 2 at hcircle
    have hnorm := norm_sub_real_eq_radius_sq hp.2.1
    rw [← h0] at hcircle hnorm
    rw [hpre] at hnorm
    nlinarith only [hcircle, hnorm]

/-- Positivity of the actual upper-half-plane point fixes the genuine
positive square-root branch for the perpendicular foot. -/
theorem vertical_common_perpendicular_foot_im
    (c r : ℝ) (hr : 0 < r) (N : HalfPlaneLine) (p : ℍ)
    (hp : (HalfPlaneLine.vertical 0).OrthogonalAt N p)
    (hK : (HalfPlaneLine.circle c r hr).Orthogonal N) :
    p.im = Real.sqrt (c ^ 2 - r ^ 2) := by
  rw [← vertical_common_perpendicular_foot_im_sq c r hr N p hp hK,
    Real.sqrt_sq_eq_abs, abs_of_pos p.im_pos]

/-- In the actual two-endpoint description of the second complete line,
the genuine perpendicular foot has height sqrt(a*b), with its positive
branch selected by membership in the upper half-plane. -/
theorem vertical_common_perpendicular_foot_im_endpoints
    (a b : ℝ) (hr : 0 < |a - b| / 2) (N : HalfPlaneLine) (p : ℍ)
    (hp : (HalfPlaneLine.vertical 0).OrthogonalAt N p)
    (hK : (HalfPlaneLine.circle ((a + b) / 2) (|a - b| / 2) hr).Orthogonal N) :
    p.im = Real.sqrt (a * b) := by
  have heq := vertical_common_perpendicular_foot_im ((a + b) / 2) (|a - b| / 2) hr N p hp hK
  have hr2 : (|a - b| / 2) ^ 2 = (a - b) ^ 2 / 4 := by
    rw [div_pow, sq_abs]
    norm_num
  have hpoly : ((a + b) / 2) ^ 2 - (|a - b| / 2) ^ 2 = a * b := by
    rw [hr2]
    ring
  rwa [hpoly] at heq

/-- The elementary positive endpoint-product formula is a genuine real
analytic scalar germ. No analytic eigenvectors or foot regularity are assumed. -/
theorem analyticAt_vertical_commonFoot_height
    {n : ℕ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hpos : 0 < a x * b x) :
    AnalyticAt ℝ (fun y => Real.sqrt (a y * b y)) x :=
  ((ha.contDiffAt.mul hb.contDiffAt).sqrt hpos.ne').analyticAt

end LowDimensionalTopology.Geometry.Hyperbolic
