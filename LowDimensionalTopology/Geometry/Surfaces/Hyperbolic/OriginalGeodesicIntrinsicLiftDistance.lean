module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TubularGeodesicNeighborhood
public import LowDimensionalTopology.External.LiZhongQC.Ch11.S36_Hamilton
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableLiftBounds
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.RectifiableAffineReparam

/-!
# Intrinsic distance to the complete geodesic-trace preimage

Every continuous BV curve in the half-plane projects to an original-atlas
rectifiable curve with the same full length. Conversely, path lifting starts
an arbitrary original rectifiable curve at any prescribed covering point,
and its endpoint distance is bounded by that original full length. Taking the
two infima gives the distance formula, also in any prescribed real conjugate
covering.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open LowDimensionalTopology.Geometry.Hyperbolic

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

private theorem OriginalClosedGeodesic.distanceToTrace_le_projected_length
    (q : OriginalClosedGeodesic M) (z w : ℍ)
    (hw : M.halfPlaneCover w ∈ Set.range q.curve)
    (c : RectifiableCurve) (hc : c.IsPathIn LiZhongQC.upperHalf z w) :
    q.distanceToTrace (M.halfPlaneCover z) ≤
      c.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
  let u := c.unitAffine
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (u.curve t).im :=
    hc.2.2 ⟨c.a + (c.b - c.a) * t, c.unitAffine_maps ht, rfl⟩
  let e : C(I, ℍ) := ⟨fun t => ⟨u.curve t, hpos t t.property⟩,
    Continuous.upperHalfPlaneMk
      (u.continuous.comp_continuous continuous_subtype_val (fun t => t.property)) _⟩
  let α : C(I, X) := ⟨fun t => M.halfPlaneCover (e t),
    M.halfPlaneCover_covering.continuous.comp e.continuous⟩
  have hrect : R.toRiemannAtlas.IsRectifiableCurve α :=
    (M.chartwiseRectifiable_iff_exists_rectifiable_lift α).mpr
      ⟨u, rfl, rfl, hpos, fun _ => rfl⟩
  let r : RiemannSurfaceRectifiableCurvePiece R := ⟨α, hrect⟩
  have he0 : e 0 = z := by
    apply UpperHalfPlane.ext
    simpa [e, u, RectifiableCurve.unitAffine] using hc.1
  have he1 : e 1 = w := by
    apply UpperHalfPlane.ext
    simpa [e, u, RectifiableCurve.unitAffine] using hc.2.1
  have hr0 : r.curve 0 = M.halfPlaneCover z := congrArg M.halfPlaneCover he0
  have hr1 : r.curve 1 ∈ Set.range q.curve := by
    change M.halfPlaneCover (e 1) ∈ Set.range q.curve
    rwa [he1]
  have hlen : M.rectifiableCurveLength r =
      c.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
    exact (M.rectifiableCurveLength_eq_of_lift r u rfl rfl hpos (fun _ => rfl)).trans
      (c.unitAffine_weightedLength _)
  unfold OriginalClosedGeodesic.distanceToTrace
  exact iInf_le_of_le r (iInf_le_of_le hr0 (iInf_le_of_le hr1 hlen.le))

private theorem OriginalClosedGeodesic.distanceToTrace_le_lift_distance
    (q : OriginalClosedGeodesic M) (z w : ℍ)
    (hw : M.halfPlaneCover w ∈ Set.range q.curve) :
    q.distanceToTrace (M.halfPlaneCover z) ≤ ENNReal.ofReal (dist z w) := by
  rw [← halfPlane_rectifiable_distance z w]
  refine le_iInf fun c => le_iInf fun hc => ?_
  exact q.distanceToTrace_le_projected_length z w hw c hc

private theorem OriginalClosedGeodesic.lift_distance_inf_le_distanceToTrace
    (q : OriginalClosedGeodesic M) (z : ℍ) :
    (⨅ w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve},
      ENNReal.ofReal (dist z w.val)) ≤ q.distanceToTrace (M.halfPlaneCover z) := by
  unfold OriginalClosedGeodesic.distanceToTrace
  refine le_iInf fun c => le_iInf fun hstart => le_iInf fun hend => ?_
  let e := M.halfPlaneCover_covering.liftPath c.curve z hstart
  have he (t : I) : M.halfPlaneCover (e t) = c.curve t :=
    congrFun (M.halfPlaneCover_covering.liftPath_lifts c.curve z hstart) t
  have he0 : e 0 = z := M.halfPlaneCover_covering.liftPath_zero c.curve z hstart
  let w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve} :=
    ⟨e 1, by rw [he]; exact hend⟩
  calc
    (⨅ w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve},
        ENNReal.ofReal (dist z w.val)) ≤ ENNReal.ofReal (dist z (e 1)) := iInf_le _ w
    _ = ENNReal.ofReal (dist (e 0) (e 1)) := by rw [he0]
    _ ≤ M.rectifiableCurveLength c :=
      M.dist_le_rectifiable_length_of_continuous_lift c e he

/-- The full original intrinsic distance is the infimum of half-plane
distances to the complete trace preimage in the original covering. -/
theorem OriginalClosedGeodesic.distanceToTrace_eq_lift_iInf
    (q : OriginalClosedGeodesic M) (z : ℍ) :
    q.distanceToTrace (M.halfPlaneCover z) =
      ⨅ w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve},
        ENNReal.ofReal (dist z w.val) := by
  exact le_antisymm
    (le_iInf fun w => q.distanceToTrace_le_lift_distance z w.val w.property)
    (q.lift_distance_inf_le_distanceToTrace z)

/-- The actual full intrinsic distance is the infimum of hyperbolic distances
to the complete trace preimage in the prescribed adjusted covering. -/
theorem originalGeodesicIntrinsicLiftDistance
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    ∀ z : ℍ, q.distanceToTrace (pQ z) =
      ⨅ w : {w : ℍ // pQ w ∈ Set.range q.curve},
        ENNReal.ofReal (dist z w.val) := by
  intro pQ z
  change q.distanceToTrace (M.halfPlaneCover (Q⁻¹ • z)) =
    ⨅ w : {w : ℍ // M.halfPlaneCover (Q⁻¹ • w) ∈ Set.range q.curve},
      ENNReal.ofReal (dist z w.val)
  apply le_antisymm
  · refine le_iInf fun w => ?_
    have h := q.distanceToTrace_le_lift_distance (Q⁻¹ • z) (Q⁻¹ • w.val) w.property
    simpa only [dist_smul] using h
  · refine le_trans ?_ (q.lift_distance_inf_le_distanceToTrace (Q⁻¹ • z))
    refine le_iInf fun w => ?_
    let wQ : {w : ℍ // M.halfPlaneCover (Q⁻¹ • w) ∈ Set.range q.curve} :=
      ⟨Q • w.val, by simpa only [inv_smul_smul] using w.property⟩
    calc
      (⨅ w : {w : ℍ // M.halfPlaneCover (Q⁻¹ • w) ∈ Set.range q.curve},
          ENNReal.ofReal (dist z w.val)) ≤ ENNReal.ofReal (dist z (Q • w.val)) :=
        iInf_le _ wQ
      _ = ENNReal.ofReal (dist (Q⁻¹ • z) w.val) := by
        congr 1
        rw [← dist_smul Q (Q⁻¹ • z) w.val]
        simp only [smul_inv_smul]

end LowDimensionalTopology.Geometry.Surfaces
