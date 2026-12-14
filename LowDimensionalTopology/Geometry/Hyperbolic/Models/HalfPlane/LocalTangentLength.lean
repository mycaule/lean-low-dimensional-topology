/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.GeodesicMinimizers
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HalfPlanes

/-! Actual local differentiable maps preserving the half-plane weighted
tangent norm preserve every actual C1 piece contained in their domain.
On any hyperbolically convex patch this bounds the actual point distance;
no distance-preservation assumption is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Map a genuine C1 piece through an actual local differentiable map,
retaining its actual derivative and its original whole parameter interval. -/
def C1CurvePiece.mapLocalTangent (c : C1CurvePiece)
    (U : Set ℍ) (F : ℍ → ℍ) (D : ℍ → ℂ →L[ℝ] ℂ)
    (hFc : ContinuousOn F U) (hDc : ContinuousOn D U)
    (hD : ∀ z ∈ U, HasFDerivAt
      (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hcurve : ∀ t ∈ Icc c.a c.b, c.curve t ∈ U) : C1CurvePiece where
  a := c.a
  b := c.b
  ordered := c.ordered
  curve t := F (c.curve t)
  velocity t := D (c.curve t) (c.velocity t)
  continuous_curve := hFc.comp c.continuous_curve hcurve
  continuous_velocity := (hDc.comp c.continuous_curve hcurve).clm_apply c.continuous_velocity
  hasDerivWithin t ht := by
    have hh := (hD (c.curve t) (hcurve t ht)).comp_hasDerivWithinAt t (c.hasDerivWithin t ht)
    have he : ((fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) ∘
        (fun s => (c.curve s : ℂ))) = (fun s => (F (c.curve s) : ℂ)) := by
      funext s
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    rw [he] at hh
    exact hh

/-- The exact local weighted tangent identity preserves the integral
length of the original C1 curve, including both one-sided endpoints. -/
theorem C1CurvePiece.mapLocalTangent_length (c : C1CurvePiece)
    (U : Set ℍ) (F : ℍ → ℍ) (D : ℍ → ℂ →L[ℝ] ℂ)
    (hFc : ContinuousOn F U) (hDc : ContinuousOn D U)
    (hD : ∀ z ∈ U, HasFDerivAt
      (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hcurve : ∀ t ∈ Icc c.a c.b, c.curve t ∈ U)
    (hspeed : ∀ z ∈ U, ∀ v : ℂ, ‖D z v‖ / (F z).im = ‖v‖ / z.im) :
    (c.mapLocalTangent U F D hFc hDc hD hcurve).length = c.length := by
  unfold C1CurvePiece.length
  apply intervalIntegral.integral_congr
  intro t ht
  change ‖D (c.curve t) (c.velocity t)‖ / (F (c.curve t)).im = ‖c.velocity t‖ / (c.curve t).im
  change t ∈ uIcc c.a c.b at ht
  rw [uIcc_of_le c.ordered] at ht
  exact hspeed _ (hcurve t ht) _

/-- Every convex patch contains an actual minimizing C1 piece between
any two of its points, with its entire trace retained in that patch. -/
theorem exists_length_minimizing_piece_mem
    {U : Set ℍ} (hU : HConvex U) {z w : ℍ} (hz : z ∈ U) (hw : w ∈ U) :
    ∃ c : C1CurvePiece, c.curve c.a = z ∧ c.curve c.b = w ∧ c.length = dist z w ∧
      ∀ t ∈ Icc c.a c.b, c.curve t ∈ U := by
  by_cases hzw : z = w
  · subst w
    refine ⟨constantPausePiece z, rfl, rfl, ?_, fun _ _ => hz⟩
    rw [constantPausePiece_length, dist_self]
  · obtain ⟨c, hc0, hc1, hmin⟩ := exists_length_minimizing_piece z w
    let p : PiecewiseC1Curve (c.curve c.a) (c.curve c.b) := .cons c (.nil _)
    have hminp : p.length = dist (c.curve c.a) (c.curve c.b) := by
      simpa only [p, PiecewiseC1Curve.length, add_zero, hc0, hc1] using hmin
    have htrace := p.trace_eq_closedHSegment_of_minimizing (by simpa only [hc0, hc1] using hzw) hminp
    refine ⟨c, hc0, hc1, hmin, ?_⟩
    intro t ht
    apply hU z hz w hw
    rw [← hc0, ← hc1, ← htrace]
    exact Or.inl ⟨t, ht, rfl⟩

/-- Exact weighted tangent preservation makes an actual local map
nonexpanding on every convex patch of its original domain. -/
theorem dist_le_of_local_weighted_tangent
    {U : Set ℍ} (hU : HConvex U) (F : ℍ → ℍ) (D : ℍ → ℂ →L[ℝ] ℂ)
    (hFc : ContinuousOn F U) (hDc : ContinuousOn D U)
    (hD : ∀ z ∈ U, HasFDerivAt
      (fun w : ℂ => (F (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hspeed : ∀ z ∈ U, ∀ v : ℂ, ‖D z v‖ / (F z).im = ‖v‖ / z.im)
    {z w : ℍ} (hz : z ∈ U) (hw : w ∈ U) : dist (F z) (F w) ≤ dist z w := by
  obtain ⟨c, hc0, hc1, hmin, hcurve⟩ := exists_length_minimizing_piece_mem hU hz hw
  have hh := (c.mapLocalTangent U F D hFc hDc hD hcurve).dist_le_length
  rw [c.mapLocalTangent_length U F D hFc hDc hD hcurve hspeed, hmin] at hh
  change dist (F (c.curve c.a)) (F (c.curve c.b)) ≤ dist z w at hh
  rwa [hc0, hc1] at hh

end LowDimensionalTopology.Geometry.Hyperbolic
