module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.ModelCoordinates
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! The fixed locus of a genuinely nonexpanding map of the native hyperbolic
plane is geodesically convex. In particular a genuine nonexpanding retraction
has convex range. This follows from actual segment uniqueness and distances;
no convexity or geodesic-preservation certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A point on the actual native segment is determined by its distance from
the first endpoint, including the degenerate one-point segment. -/
theorem eq_of_mem_closedHSegment_of_left_distance_eq {x y u v : ℍ}
    (hu : u ∈ closedHSegment x y) (hv : v ∈ closedHSegment x y)
    (hdist : dist x u = dist x v) : u = v := by
  by_cases hxy : x = y
  · subst y
    rw [closedHSegment_self] at hu hv
    exact (mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm
  · obtain ⟨γ, hγ, s, t, hst, hs, ht, a, ha, rfl⟩ := hu
    have hst' : s < t := lt_of_le_of_ne hst (fun h => hxy (hs.symm.trans ((congrArg γ h).trans ht)))
    rw [← hs, ← ht, closedHSegment_eq_image_Icc hγ hst'] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [← hs, hγ.1.dist_eq, hγ.1.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ha.1), abs_of_nonpos (sub_nonpos.mpr hb.1)] at hdist
    exact congrArg γ (by linarith)

/-- Native hyperbolic segment points between two fixed points of a
nonexpanding map are themselves fixed, by both sharp distance inequalities. -/
theorem hConvex_fixedPoints_of_nonexpanding (r : ℍ → ℍ) (hr : LipschitzWith 1 r) :
    HConvex {z : ℍ | r z = z} := by
  intro x hx y hy z hz
  change r x = x at hx
  change r y = y at hy
  change r z = z
  by_cases hxy : x = y
  · subst y
    rw [closedHSegment_self] at hz
    exact (mem_singleton_iff.mp hz) ▸ hx
  · have hleft : dist x (r z) ≤ dist x z := by
      simpa only [hx, NNReal.coe_one, one_mul] using hr.dist_le_mul x z
    have hright : dist (r z) y ≤ dist z y := by
      simpa only [hy, NNReal.coe_one, one_mul] using hr.dist_le_mul z y
    have hsum := dist_triangle_eq_of_mem_closedHSegment hz
    have htriangle := dist_triangle x (r z) y
    have heq : dist x (r z) + dist (r z) y = dist x y := by linarith
    have hleftEq : dist x (r z) = dist x z := by linarith
    exact eq_of_mem_closedHSegment_of_left_distance_eq
      (mem_closedHSegment_of_dist_triangle_eq hxy heq) hz hleftEq

/-- The range of an actual idempotent nonexpanding map is genuinely
hyperbolically convex in the original upper-half-plane metric. -/
theorem hConvex_range_of_nonexpanding_retraction (r : ℍ → ℍ)
    (hr : LipschitzWith 1 r) (hid : ∀ z, r (r z) = r z) : HConvex (range r) := by
  have heq : range r = {z : ℍ | r z = z} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact hid w
    · intro hz
      exact ⟨z, hz⟩
  rw [heq]
  exact hConvex_fixedPoints_of_nonexpanding r hr

end LowDimensionalTopology.Geometry.Hyperbolic
