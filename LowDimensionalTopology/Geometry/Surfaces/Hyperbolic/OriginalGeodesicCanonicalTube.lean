module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicIntrinsicLiftDistance
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.CanonicalRegion.CollarWidth
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.HyperbolicProducts

/-!
# Original intrinsic tubes and canonical covering regions

The original full rectifiable distance identifies every positive-radius tube
with the projection of the tube about any actual full-period covering axis.
At the collar half-width, this is exactly the existing canonical region.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  {M : HyperbolicSurfaceModel R}

/-- The actual original radial tube is the image of the same-radius tube
around any full-period covering axis. -/
theorem OriginalClosedGeodesic.tubularNeighborhood_eq_axisTube_image_of_covers
    (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (a : ℝ) (ha : 0 < a) :
    q.tubularNeighborhood a = M.halfPlaneCover ''
      {z : ℍ | (hHyperbolicAxis A hA ht).pointDist z < a} := by
  let := R.toRiemannAtlas.toChartedSpace
  let L := hHyperbolicAxis A hA ht
  have htrace : Set.range q.curve = M.halfPlaneCover '' L.carrier :=
    q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  have hDistance (z : ℍ) : q.distanceToTrace (M.halfPlaneCover z) =
      ⨅ w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve},
        ENNReal.ofReal (dist z w.val) := q.distanceToTrace_eq_lift_iInf z
  ext x
  constructor
  · intro hx
    change q.distanceToTrace x < ENNReal.ofReal a at hx
    obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective x
    have hnear :
        (⨅ w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve},
          ENNReal.ofReal (dist z w.val)) < ENNReal.ofReal a := by
      rw [← hDistance z, hz]
      exact hx
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hnear
    have hw' : dist z w.val < a := (ENNReal.ofReal_lt_ofReal_iff ha).mp hw
    have hwtrace : M.halfPlaneCover w.val ∈ M.halfPlaneCover '' L.carrier := by
      rw [← htrace]
      exact w.property
    obtain ⟨v, hv, hvw⟩ := hwtrace
    obtain ⟨δ, hδ, hδv⟩ := (hp.2.2.2 v w.val).mp hvw
    have hdist : dist (δ⁻¹ • z) v = dist z w.val := by
      calc
        dist (δ⁻¹ • z) v = dist (δ⁻¹ • z) (δ⁻¹ • w.val) := by
          rw [← hδv, inv_smul_smul]
        _ = dist z w.val := (isometry_smul ℍ δ⁻¹).dist_eq _ _
    have hpoint : L.pointDist (δ⁻¹ • z) < a :=
      (Metric.infDist_le_dist_of_mem hv).trans_lt (hdist.symm ▸ hw')
    exact ⟨δ⁻¹ • z, hpoint,
      (LiZhongQC.s30a_p_smul hp (Γ.inv_mem hδ) z).trans hz⟩
  · rintro ⟨z, hz, rfl⟩
    change q.distanceToTrace (M.halfPlaneCover z) < ENNReal.ofReal a
    rw [hDistance]
    let w : {w : ℍ // M.halfPlaneCover w ∈ Set.range q.curve} :=
      ⟨L.orthogonalFoot z, by
        rw [htrace]
        exact ⟨L.orthogonalFoot z, L.orthogonalFoot_mem z, rfl⟩⟩
    have hdist : dist z (L.orthogonalFoot z) < a := by
      rw [← L.pointDist_eq_orthogonalFoot z]
      exact hz
    exact (iInf_le _ w).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha).mpr hdist)

/-- The prescribed collar-width tube of the original geodesic is exactly
the image of its full-period canonical covering region. -/
theorem OriginalClosedGeodesic.tubularNeighborhood_collarHalfWidth_eq_canonical_image
    (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    q.tubularNeighborhood (collarHalfWidth q.length.toReal) =
      M.halfPlaneCover '' hCanonicalRegion A := by
  have hA : realSLMobius A ≠ 1 := by
    intro he
    have hsq := hSL_trace_sq_of_projection_one A he
    linarith
  have hTA := hHyperbolic_translationLength_pos A hA ht
  have hlen : q.length.toReal = hTranslationLength (hSLIsometry A) := by
    rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov,
      ENNReal.toReal_ofReal hTA.le]
  rw [q.tubularNeighborhood_eq_axisTube_image_of_covers hp A hAΓ hA ht hcov
    _ (collarHalfWidth_pos q.length_toReal_pos)]
  rw [canonical_region_hyperbolic_tube A ((realSLMobius_hyperbolic_iff A hA).mpr ht),
    ← hlen]

end LowDimensionalTopology.Geometry.Surfaces
