module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.KleinDistance
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

/-! # Every ideal point is approached by the orbit of any lift -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces

theorem klein_norm_lt (z : ℍ) : ‖halfPlaneKleinCoordinate z‖ < 1 := by
  rw [← mem_ball_zero_iff, ← range_halfPlaneKleinCoordinate]
  exact mem_range_self z

private theorem klein_unit (z : ℍ) :
    halfPlaneKleinHeight z ^ 2 * (1 - ‖halfPlaneKleinCoordinate z‖ ^ 2) = 1 := by
  have h := halfPlaneKleinHeight_lorentz_unit z
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rwa [mul_sub, mul_one]

/-- Bounded hyperbolic displacement forces Euclidean displacement to tend to
zero at the ideal circle. The fourth power avoids division and square roots. -/
theorem klein_displacement (z w : ℍ) :
    dist (halfPlaneKleinCoordinate z) (halfPlaneKleinCoordinate w) ^ 4 ≤
      4 * Real.cosh (dist z w) ^ 2 * (1 - ‖halfPlaneKleinCoordinate z‖ ^ 2) := by
  let K := halfPlaneKleinCoordinate
  let H := halfPlaneKleinHeight
  let g := 1 - inner ℝ (K z) (K w)
  have h (u : ℍ) : ‖K u‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (klein_norm_lt u).le 2
  have hgap : dist (K z) (K w) ^ 2 ≤ 2 * g := by
    rw [dist_eq_norm, norm_sub_sq_real]
    dsimp only [g]
    linarith [h z, h w]
  have hc : Real.cosh (dist z w) = H z * H w * g := by
    rw [← halfPlanePoint_cosh_distance]
    simp only [halfPlanePointSpatial, real_inner_smul_left, real_inner_smul_right, H, K, g]
    ring
  have hw : 1 ≤ H w ^ 2 := by
    change 1 ≤ halfPlaneKleinHeight w ^ 2
    linarith [halfPlaneKleinHeight_lorentz_unit w,
      sq_nonneg ‖halfPlaneKleinHeight w • halfPlaneKleinCoordinate w‖]
  calc
    _ = (dist (K z) (K w) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (2 * g) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hgap 2
    _ ≤ (2 * g) ^ 2 * H w ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hw
    _ = _ := by
      rw [hc]
      have hu : H z ^ 2 * (1 - ‖K z‖ ^ 2) = 1 := klein_unit z
      change _ = 4 * (H z * H w * g) ^ 2 * (1 - ‖K z‖ ^ 2)
      linear_combination -4 * g ^ 2 * H w ^ 2 * hu

variable {X : Type*} [TopologicalSpace X]

def kleinFiber (S : ClosedHyperbolicSurface X) (p : X) : Set ℂ :=
  halfPlaneKleinCoordinate '' (S.model.halfPlaneCover ⁻¹' {p})

theorem circle_in_orbit_closure (S : ClosedHyperbolicSurface X) (p : X)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ξ ∈ closure (kleinFiber S p) := by
  let : MetricSpace X := S.metricSpace
  let : CompactSpace X := S.compactSpace
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  let F := kleinFiber S p
  let E := {z : ℂ | infDist z F ^ 4 ≤ 4 * Real.cosh C ^ 2 * (1 - ‖z‖ ^ 2)}
  have he : IsClosed E :=
    isClosed_le ((continuous_infDist_pt F).pow 4)
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
  have hb : ball (0 : ℂ) 1 ⊆ E := by
    rw [← range_halfPlaneKleinCoordinate]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, hd⟩ := S.model.exists_distance_realizing_halfPlane_lift z p
    have hle : dist z w ≤ C := hd ▸ hC (mem_univ (S.model.halfPlaneCover z)) (mem_univ p)
    have hc := Real.cosh_strictMonoOn.monotoneOn dist_nonneg (dist_nonneg.trans hle) hle
    have hw' : halfPlaneKleinCoordinate w ∈ F := ⟨w, hw, rfl⟩
    have hz : ‖halfPlaneKleinCoordinate z‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (klein_norm_lt z).le 2
    refine (pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hw') 4).trans ?_
    refine (klein_displacement z w).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.cosh_pos _).le hc 2) (by norm_num)) (sub_nonneg.mpr hz)
  have hx : ξ ∈ closure (ball (0 : ℂ) 1) := by
    simp [closure_ball, mem_closedBall, hξ]
  have h := closure_minimal hb he hx
  change infDist ξ F ^ 4 ≤ 4 * Real.cosh C ^ 2 * (1 - ‖ξ‖ ^ 2) at h
  rw [hξ, one_pow, sub_self, mul_zero] at h
  obtain ⟨z, hz⟩ := S.model.halfPlaneCover_surjective p
  exact (mem_closure_iff_infDist_zero (s := F) ⟨_, z, hz, rfl⟩).mpr
    (eq_zero_of_pow_eq_zero (le_antisymm h (by positivity)))

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
