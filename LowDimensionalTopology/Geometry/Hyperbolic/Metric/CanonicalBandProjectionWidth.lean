module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.SignedAxisTwistDistanceLowerBound

/-! Avoidance of the actual canonical slope band bounds the projection
width of an ultraparallel complete geodesic and separates its period image. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

private theorem circle_endpoint_bound_of_canonicalBand_avoidance
    (c r : ℝ) (hr : 0 < r) (hcr : r ^ 2 < c ^ 2) (s : ℝ) (hs : 0 < s)
    (hdis : Disjoint (HalfPlaneLine.circle c r hr).carrier (hCanonicalRegion (hLogDilationSL s))) :
    |c| + r ≤ Real.exp (2 * s) * (|c| - r) := by
  have hc : c ≠ 0 := by intro he; rw [he] at hcr; nlinarith
  have hcabs : 0 < |c| := abs_pos.mpr hc
  have hgap : 0 < c ^ 2 - r ^ 2 := sub_pos.mpr hcr
  let u := Real.sqrt (c ^ 2 - r ^ 2)
  have hu : 0 < u := Real.sqrt_pos.mpr hgap
  have hu2 : u ^ 2 = c ^ 2 - r ^ 2 := Real.sq_sqrt hgap.le
  let x := (c ^ 2 - r ^ 2) / c
  let y := r * u / |c|
  have hy : 0 < y := div_pos (mul_pos hr hu) hcabs
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have hx : x - c = -(r ^ 2) / c := by dsimp only [x]; field_simp; ring
  have hy2 : y ^ 2 = r ^ 2 * (c ^ 2 - r ^ 2) / c ^ 2 := by
    dsimp only [y]
    rw [div_pow, mul_pow, hu2, sq_abs]
  have hz : z ∈ (HalfPlaneLine.circle c r hr).carrier := by
    apply norm_sub_real_eq_of_sq hr
    change (x - c) ^ 2 + y ^ 2 = r ^ 2
    rw [hx, hy2, div_pow, neg_sq]
    field_simp
    ring
  have hnot : z ∉ hCanonicalRegion (hLogDilationSL s) := fun hzS => disjoint_left.mp hdis hz hzS
  rw [hCanonicalRegion_logDilation] at hnot
  have hle : y ≤ |Real.sinh s * x| := le_of_not_gt hnot
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hxabs : |x| = (c ^ 2 - r ^ 2) / |c| := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hgap]
  rw [abs_mul, abs_of_pos hsinh, hxabs] at hle
  change r * u / |c| ≤ Real.sinh s * ((c ^ 2 - r ^ 2) / |c|) at hle
  rw [← mul_div_assoc] at hle
  have hru : r * u ≤ Real.sinh s * (c ^ 2 - r ^ 2) := (div_le_div_iff_of_pos_right hcabs).mp hle
  have hrs : r ≤ Real.sinh s * u := by rw [← hu2] at hru; nlinarith
  have hsq := (sq_le_sq₀ hr.le (mul_nonneg hsinh.le hu.le)).mpr hrs
  rw [mul_pow, hu2] at hsq
  have hid : r ^ 2 * Real.cosh s ^ 2 - r ^ 2 * Real.sinh s ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq s
  have hrc : r * Real.cosh s ≤ Real.sinh s * |c| := by
    apply (sq_le_sq₀ (mul_nonneg hr.le (Real.cosh_pos s).le) (mul_nonneg hsinh.le hcabs.le)).mp
    rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  have he : Real.exp (2 * s) * (|c| - r) - (|c| + r) =
      2 * Real.exp s * (Real.sinh s * |c| - Real.cosh s * r) := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      show Real.exp (2 * s) = Real.exp s * Real.exp s by rw [← Real.exp_add]; congr 1; ring]
    field_simp
    ring
  have hp : 0 ≤ 2 * Real.exp s * (Real.sinh s * |c| - Real.cosh s * r) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by simpa only [mul_comm r] using hrc))
  linarith

private theorem norm_lt_circle_outer_endpoint (c r : ℝ) (hr : 0 < r)
    (hc : c ≠ 0) (z : ℍ) (hz : z ∈ (HalfPlaneLine.circle c r hr).carrier) :
    ‖(z : ℂ)‖ < |c| + r := by
  have hzs := norm_sub_real_eq_radius_sq hz
  have hux : |z.re - c| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]
    nlinarith [sq_pos_of_pos z.im_pos]
  have hp : c * (z.re - c) < |c| * r := by
    calc
      _ ≤ |c * (z.re - c)| := le_abs_self _
      _ = |c| * |z.re - c| := abs_mul _ _
      _ < _ := mul_lt_mul_of_pos_left hux (abs_pos.mpr hc)
  have hn := norm_sub_real_sq 0 z
  simp only [Complex.ofReal_zero, sub_zero] at hn
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |c| + r)).mp
  nlinarith [sq_abs c]

theorem HalfPlaneLine.disjoint_logDilation_image_of_canonicalBand_avoidance
    (L : HalfPlaneLine) (hL : (HalfPlaneLine.vertical 0).HDisjoint L)
    (s : ℝ) (hs : 0 < s)
    (havoid : Disjoint L.carrier (hCanonicalRegion (hLogDilationSL s))) :
    Disjoint L.carrier ((hLogDilationSL s • · : ℍ → ℍ) '' L.carrier) := by
  obtain ⟨c, r, hr, rfl, hcr⟩ := vertical_hDisjoint_circle_data L hL
  have hc : c ≠ 0 := by intro he; rw [he] at hcr; nlinarith
  have hend := circle_endpoint_bound_of_canonicalBand_avoidance c r hr hcr s hs havoid
  apply disjoint_left.mpr
  rintro z hz ⟨w, hw, rfl⟩
  have hupper := norm_lt_circle_outer_endpoint c r hr hc _ hz
  have hlow : |c| - r ≤ ‖(w : ℂ)‖ := by
    have h := norm_sub_norm_le (c : ℂ) (w : ℂ)
    rw [norm_sub_rev, hw, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  rw [hLogDilationSL_coe, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hupper
  have hb := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (2 * s)).le
  linarith

theorem HalfPlaneLine.verticalAxisProjectionCoordinate_diameter_le_of_canonicalBand_avoidance
    (L : HalfPlaneLine) (hL : (HalfPlaneLine.vertical 0).HDisjoint L)
    (s : ℝ) (hs : 0 < s)
    (havoid : Disjoint L.carrier (hCanonicalRegion (hLogDilationSL s)))
    (z w : ℍ) (hz : z ∈ L.carrier) (hw : w ∈ L.carrier) :
    dist (verticalAxisProjectionCoordinate z) (verticalAxisProjectionCoordinate w) ≤ 2 * s := by
  have hdis := L.disjoint_logDilation_image_of_canonicalBand_avoidance hL s hs havoid
  have he : 2 * s / 2 = s := by ring
  apply L.verticalAxisProjectionCoordinate_diameter_le_of_logDilation hL (2 * s) (by positivity)
    (he.symm ▸ hdis) z w hz hw

end LowDimensionalTopology.Geometry.Hyperbolic
