module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorCommonPerpendiculars
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.AnnularSixFeetData
public import LowDimensionalTopology.Geometry.Polygon.Hexagon.SixFeetRightHexagon
public import LowDimensionalTopology.Geometry.Polygon.Hexagon.HexagonPolygonAdapters
public import LowDimensionalTopology.Geometry.Polygon.Area.PolygonArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Area.NativeIsometryMeasure

/-! Actual area of the right hexagon made from the unchanged original annular
mirrors and their six common-perpendicular feet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Polygon
open Hyperbolic

/-- The genuine density area of every actual right hexagon is pi. -/
theorem RightHexagon.toDiscPolygon_area (Q : RightHexagon) :
    Q.toDiscPolygon.area = ENNReal.ofReal Real.pi := by
  rw [Q.toDiscPolygon.area_eq_original_angle_defect]
  simp_rw [Q.toDiscPolygon_angle]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- The original half-plane closed carrier has the same area; adding its
six actual geodesic edges contributes zero density measure. -/
theorem RightHexagon.halfPlane_closedCarrier_volume (Q : RightHexagon) :
    volume {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈
      Q.toDiscPolygon.closedCarrier} = ENNReal.ofReal Real.pi := by
  rw [Q.toDiscPolygon.halfPlane_closedCarrier_volume_eq_interior,
    ← Q.toDiscPolygon.area_eq_halfPlane_volume, Q.toDiscPolygon_area]

/-- Two isometric copies of the actual closed hexagon have area at most two pi. -/
theorem RightHexagon.halfPlane_closedCarrier_union_volume_le
    (Q : RightHexagon) (f : ℍ ≃ᵢ ℍ) :
    let C := {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈
      Q.toDiscPolygon.closedCarrier}
    volume (C ∪ f '' C) ≤ ENNReal.ofReal (2 * Real.pi) := by
  let C := {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈
    Q.toDiscPolygon.closedCarrier}
  have hC : MeasurableSet C :=
    (Q.toDiscPolygon.closedCarrier_isClosed.preimage
      (isEmbedding_discToClosedModel.continuous.comp cayleyHomeomorph.continuous)).measurableSet
  have himage : volume (f '' C) = volume C := by
    have hset : f '' C = f.symm ⁻¹' C := f.toEquiv.image_eq_preimage_symm C
    rw [hset]
    exact (nativeIsometry_measurePreserving f.symm).measure_preimage hC.nullMeasurableSet
  calc
    volume (C ∪ f '' C) ≤ volume C + volume (f '' C) := measure_union_le _ _
    _ = ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi := by
      rw [himage, Q.halfPlane_closedCarrier_volume]
    _ = ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
      congr 1
      ring

/-- The six genuine support-side inequalities put a point in the actual
closed Jordan hexagon, rather than an auxiliary prescribed region. -/
theorem RightHexagon.mem_closedCarrier_of_side_normals (Q : RightHexagon)
    (z : ℍ)
    (hz : ∀ i : Fin 6, 0 ≤ (Q.side i).normalTimeAt z *
      (Q.side i).normalTimeAt (Q.vertex (i + 2))) :
    discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier := by
  have himage := Q.polygonSupportData.toCenteredData.closedModelClosure_image
  change closedKleinCoordinate '' Q.toDiscPolygon.closedCarrier =
    {w : ℂ | ∀ i : Fin 6, inner ℝ (Q.polygonNormal i) w ≤ Q.polygonOffset i} at himage
  have hs : closedKleinCoordinate (discToClosedModel (halfPlaneToDisc z)) ∈
      closedKleinCoordinate '' Q.toDiscPolygon.closedCarrier := by
    rw [himage]
    intro i
    apply sub_nonpos.mp
    rw [Q.polygonSupport_gap]
    apply div_nonpos_of_nonpos_of_nonneg
    · apply neg_nonpos.mpr
      change 0 ≤ ((Q.side i).normalTimeAt (Q.vertex (i + 2)) /
        |(Q.side i).normalTimeAt (Q.vertex (i + 2))|) * (Q.side i).normalTimeAt z
      rw [div_mul_eq_mul_div, mul_comm]
      exact div_nonneg (hz i) (abs_nonneg _)
    · exact mul_nonneg (norm_nonneg _) (halfPlaneKleinHeight_pos z).le
  obtain ⟨w, hw, he⟩ := hs
  exact closedKleinCoordinate_injective he ▸ hw

end LowDimensionalTopology.Geometry.Polygon

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Polygon

/-- Every choice of actual six feet for the same original annular mirrors
constructs the genuine right hexagon with those exact vertices and sides. -/
theorem annularSixFeet_exists_rightHexagon_area (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ) :
    let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
    (S 0).OrthogonalAt K12 p12 → (S 1).OrthogonalAt K12 p21 →
    (S 1).OrthogonalAt K23 p23 → (S 2).OrthogonalAt K23 p32 →
    (S 2).OrthogonalAt K31 p31 → (S 0).OrthogonalAt K31 p13 →
    ∃ Q : RightHexagon,
      Q.vertex = ![p12, p21, p23, p32, p31, p13] ∧
      Q.side = ![K12, S 1, K23, S 2, K31, S 0] ∧
      Q.toDiscPolygon.area = ENNReal.ofReal Real.pi := by
  dsimp only
  intro h12 h21 h23 h32 h31 h13
  obtain ⟨hd01, hd02, hd12⟩ :=
    annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  obtain ⟨hinj, hdisj⟩ :=
    annular_six_feet_injective_and_nonadjacent_disjoint
      E r x (zero_lt_one.trans hE) hr hE hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13
      hd01 hd02 hd12 h12 h21 h23 h32 h31 h13
  obtain ⟨Q, hvertex, hside⟩ :=
    exists_rightHexagon_of_six_feet
      (HalfPlaneLine.circle 0 1 zero_lt_one)
      (HalfPlaneLine.circle 0 E (zero_lt_one.trans hE))
      (HalfPlaneLine.circle x r hr) K12 K23 K31
      p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 hinj hdisj
  exact ⟨Q, hvertex, hside, Q.toDiscPolygon_area⟩

end LowDimensionalTopology.Geometry.Hyperbolic
