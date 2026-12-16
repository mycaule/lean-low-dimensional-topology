module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardLengthMetric
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetricLength
import all LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetricLength

/-!
# Hubbard length within a subset with an actual convex full lift

The true nearest fiber selects the endpoint of an original C1 geodesic piece.
Convexity of the actual whole preimage keeps its entire projection in the
prescribed subset. Its original-atlas rectifiable length realizes the actual
quotient distance, so the restricted Hubbard BV infimum has that exact value.
The existing ordered-geodesic helper is reused through its defining module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

namespace HyperbolicSurfaceModel
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X} (M : HyperbolicSurfaceModel R)

/-- The actual nearest fiber and a genuinely convex whole preimage supply a
native original-atlas C¹ curve lying entirely in the prescribed subset. -/
theorem exists_c1_length_eq_distance_mem_of_hConvex_preimage
    (Q : Set X) (hQ : HConvex (M.halfPlaneCover ⁻¹' Q)) (x y : Q) :
    ∃ q : HyperbolicSurfaceC1CurvePiece M,
      q.curve 0 = x.val ∧ q.curve 1 = y.val ∧ q.length = M.distance x.val y.val ∧
        ∀ t : I, q.curve t ∈ Q := by
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x.val
  obtain ⟨w, hw, hd⟩ := M.exists_distance_realizing_halfPlane_lift z y.val
  obtain ⟨γ, hγ, a, b, hab, ha, hb⟩ := exists_ordered_geodesic_interval z w
  obtain ⟨q, hq, hlen⟩ := M.exists_projected_geodesic_c1_piece hγ a b hab
  refine ⟨q, ?_, ?_, ?_, ?_⟩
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
      _ = M.distance x.val y.val := by rw [ha, hb, ← hd, hz]
  · intro t
    rw [hq t]
    apply hQ z (show M.halfPlaneCover z ∈ Q from hz.symm ▸ x.property)
      w (show M.halfPlaneCover w ∈ Q from hw.symm ▸ y.property)
    have ht : a + (b - a) * (t : ℝ) ∈ Icc a b := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab) t.property.1]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.property.2)]
    exact ⟨γ, hγ, a, b, hab, ha, hb, _, ht, rfl⟩

/-- For a subset with genuinely convex full native preimage, the prescribed
original-atlas BV length infimum equals the actual quotient point distance. -/
theorem hubbardPieceLengthInf_eq_distance_of_hConvex_preimage
    (Q : Set X) (hQ : HConvex (M.halfPlaneCover ⁻¹' Q)) (x y : Q) :
    Geometry.Teichmuller.hubbardPieceLengthInf M Q x y = ENNReal.ofReal (M.distance x.val y.val) := by
  apply le_antisymm
  · obtain ⟨q, h₀, h₁, hlen, hmem⟩ := M.exists_c1_length_eq_distance_mem_of_hConvex_preimage Q hQ x y
    have h₀' : q.toRectifiable.curve 0 = x.val := h₀
    have h₁' : q.toRectifiable.curve 1 = y.val := h₁
    have hmem' : ∀ t : I, q.toRectifiable.curve t ∈ Q := hmem
    calc
      Geometry.Teichmuller.hubbardPieceLengthInf M Q x y ≤ M.rectifiableCurveLength q.toRectifiable :=
        iInf_le_of_le q.toRectifiable (iInf_le_of_le h₀' (iInf_le_of_le h₁' (iInf_le _ hmem')))
      _ = ENNReal.ofReal q.length := q.toRectifiable_length
      _ = ENNReal.ofReal (M.distance x.val y.val) := congrArg ENNReal.ofReal hlen
  · apply le_iInf
    intro q
    apply le_iInf
    intro h₀
    apply le_iInf
    intro h₁
    apply le_iInf
    intro _hmem
    simpa only [h₀, h₁] using M.ofReal_distance_le_rectifiableCurveLength q

end HyperbolicSurfaceModel
end LowDimensionalTopology.Geometry.Surfaces
