module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableC1Compatibility
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableLiftBounds

/-! # Point distance from lengths of curves in the original surface atlas -/

public section
noncomputable section

open Set
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

namespace HyperbolicSurfaceModel

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

/-- Endpoint distance is bounded by the full original-atlas length of each rectifiable curve. -/
theorem ofReal_distance_le_rectifiableCurveLength (q : RiemannSurfaceRectifiableCurvePiece R) :
    ENNReal.ofReal (M.distance (q.curve 0) (q.curve 1)) ≤ M.rectifiableCurveLength q := by
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective (q.curve 0)
  obtain ⟨e, he, _⟩ := M.halfPlaneCover_covering.exists_path_lifts q.curve z hz.symm
  have hproj (t : I) : M.halfPlaneCover (e t) = q.curve t := congrFun he t
  calc
    ENNReal.ofReal (M.distance (q.curve 0) (q.curve 1)) =
        ENNReal.ofReal (M.distance (M.halfPlaneCover (e 0)) (M.halfPlaneCover (e 1))) := by
      rw [hproj 0, hproj 1]
    _ ≤ ENNReal.ofReal (dist (e 0) (e 1)) :=
      ENNReal.ofReal_le_ofReal (M.distance_halfPlaneCover_le (e 0) (e 1))
    _ ≤ M.rectifiableCurveLength q := M.dist_le_rectifiable_length_of_continuous_lift q e hproj

theorem distance_le_c1_length (q : HyperbolicSurfaceC1CurvePiece M) :
    M.distance (q.curve 0) (q.curve 1) ≤ q.length := by
  apply (ENNReal.ofReal_le_ofReal_iff q.length_nonneg).mp
  rw [← q.toRectifiable_length]
  exact M.ofReal_distance_le_rectifiableCurveLength q.toRectifiable

private theorem exists_ordered_geodesic_interval (z w : ℍ) :
    ∃ γ : ℝ → ℍ, IsHGeodesicParam γ ∧ ∃ a b : ℝ, a ≤ b ∧ γ a = z ∧ γ b = w := by
  by_cases hzw : z = w
  · subst w
    let L := HalfPlaneLine.vertical z.re
    obtain ⟨γ, hγ, hr⟩ := L.exists_isometric_param
    have hzL : z ∈ L.carrier := rfl
    obtain ⟨a, ha⟩ : z ∈ Set.range γ := hr.symm ▸ hzL
    exact ⟨γ, ⟨hγ, hr.symm ▸ L.isHLine⟩, a, a, le_rfl, ha, ha⟩
  · have hz : z ∈ closedHSegment z w :=
      mem_closedHSegment_of_dist_triangle_eq hzw (by rw [dist_self, zero_add])
    obtain ⟨γ, hγ, a, b, hab, ha, hb, _⟩ := hz
    exact ⟨γ, hγ, a, b, hab, ha, hb⟩

/-- A projected geodesic interval realizes the point distance by its original-surface C¹ length. -/
theorem exists_c1_length_eq_distance (x y : X) :
    ∃ q : HyperbolicSurfaceC1CurvePiece M,
      q.curve 0 = x ∧ q.curve 1 = y ∧ q.length = M.distance x y := by
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x
  obtain ⟨w, hw, hd⟩ := M.exists_distance_realizing_halfPlane_lift z y
  obtain ⟨γ, hγ, a, b, hab, ha, hb⟩ := exists_ordered_geodesic_interval z w
  obtain ⟨q, hq, hlen⟩ := M.exists_projected_geodesic_c1_piece hγ a b hab
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa only [Set.Icc.coe_zero, mul_zero, add_zero, ha, hz] using hq 0
  · have hparam : a + (b - a) * ((1 : I) : ℝ) = b := by
      change a + (b - a) * 1 = b
      ring
    simpa only [hparam, hb, hw] using hq 1
  · calc
      q.length = b - a := hlen
      _ = dist (γ a) (γ b) := by
        rw [hγ.1.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      _ = M.distance x y := by rw [ha, hb, ← hd, hz]

/-- Hyperbolic distance is the infimum over the parametrized rectifiable curves in the original
atlas with the specified endpoints. -/
theorem ofReal_distance_eq_iInf_rectifiableCurveLength (x y : X) :
    ENNReal.ofReal (M.distance x y) =
      ⨅ q : RiemannSurfaceRectifiableCurvePiece R, ⨅ _ : q.curve 0 = x ∧ q.curve 1 = y,
        M.rectifiableCurveLength q := by
  apply le_antisymm
  · refine le_iInf fun q => le_iInf fun he => ?_
    simpa only [he.1, he.2] using M.ofReal_distance_le_rectifiableCurveLength q
  · obtain ⟨q, h₀, h₁, hlen⟩ := M.exists_c1_length_eq_distance x y
    have he : q.toRectifiable.curve 0 = x ∧ q.toRectifiable.curve 1 = y := ⟨h₀, h₁⟩
    calc
      (⨅ r : RiemannSurfaceRectifiableCurvePiece R, ⨅ _ : r.curve 0 = x ∧ r.curve 1 = y,
          M.rectifiableCurveLength r) ≤ M.rectifiableCurveLength q.toRectifiable :=
        iInf₂_le q.toRectifiable he
      _ = ENNReal.ofReal q.length := q.toRectifiable_length
      _ = ENNReal.ofReal (M.distance x y) := congrArg ENNReal.ofReal hlen

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
