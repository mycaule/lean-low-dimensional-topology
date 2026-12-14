module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicSegments
public import Mathlib.Topology.Order.IntermediateValue

/-! Exact cross-sheet distances for the genuine imaginary-axis double of
the closed right hyperbolic half-plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem imaginaryAxisReflection_fixed_of_re_zero (c : ℍ) (hc : c.re = 0) :
    UpperHalfPlane.J • c = c := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp only [UpperHalfPlane.coe_re, imaginaryAxisReflection_re, hc, neg_zero]
  · exact imaginaryAxisReflection_im c

/-- Reflecting one endpoint preserves its genuine distance from every
point on the same actual reflection axis. -/
theorem imaginaryAxisReflection_dist_from_axis (c y : ℍ) (hc : c.re = 0) :
    dist c (UpperHalfPlane.J • y) = dist c y := by
  have hh := realGL_distance UpperHalfPlane.J c y
  rwa [imaginaryAxisReflection_fixed_of_re_zero c hc] at hh

/-- Two closed-right-half-plane points admit an actual axis crossing
realizing the cross-sheet distance exactly. Boundary points are included. -/
theorem exists_axis_point_dist_eq_reflected (x y : ℍ)
    (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ∃ c : ℍ, c.re = 0 ∧ dist x (UpperHalfPlane.J • y) = dist x c + dist y c := by
  by_cases hx0 : x.re = 0
  · refine ⟨x, hx0, ?_⟩
    rw [dist_self, zero_add, imaginaryAxisReflection_dist_from_axis x y hx0, dist_comm]
  · have hne : x ≠ UpperHalfPlane.J • y := by
      intro he
      have hr := congrArg UpperHalfPlane.re he
      rw [imaginaryAxisReflection_re] at hr
      have hpos : 0 < x.re := lt_of_le_of_ne hx (Ne.symm hx0)
      linarith
    obtain ⟨a, b, γ, s, t, _ha, _hb, _hab, hγ, hline, hst, hs, ht, _hrest⟩ :=
      exists_ordered_geodesic_distance_crossRatio x (UpperHalfPlane.J • y) hne
    have hf : Continuous (fun u : ℝ => (γ u).re) :=
      UpperHalfPlane.continuous_re.comp hγ.continuous
    have hzero : (0 : ℝ) ∈ (fun u : ℝ => (γ u).re) '' Icc s t := by
      apply intermediate_value_Icc' hst.le hf.continuousOn
      constructor
      · rw [ht, imaginaryAxisReflection_re]
        exact neg_nonpos.mpr hy
      · rwa [hs]
    obtain ⟨u, hu, hcu⟩ := hzero
    refine ⟨γ u, hcu, ?_⟩
    have hseg : γ u ∈ closedHSegment x (UpperHalfPlane.J • y) := by
      rw [← hs, ← ht, closedHSegment_eq_image_Icc ⟨hγ, hline⟩ hst]
      exact ⟨u, hu, rfl⟩
    have hd := dist_triangle_eq_of_mem_closedHSegment hseg
    rw [imaginaryAxisReflection_dist_from_axis (γ u) y hcu, dist_comm (γ u) y] at hd
    exact hd.symm

/-- Every other axis route has at least this same actual cross-sheet distance. -/
theorem reflected_dist_le_axis_route (x y c : ℍ) (hc : c.re = 0) :
    dist x (UpperHalfPlane.J • y) ≤ dist x c + dist y c := by
  have h := dist_triangle x c (UpperHalfPlane.J • y)
  rwa [imaginaryAxisReflection_dist_from_axis c y hc, dist_comm c y] at h

end LowDimensionalTopology.Geometry.Hyperbolic
