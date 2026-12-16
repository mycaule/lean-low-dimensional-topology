module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftDisjointness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleAxisPeriod

/-! Actual full-axis frames and ultraparallel lifts for distinct members
of a genuine simple geodesic multicurve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius LowDimensionalTopology.Geometry.Fuchsian

theorem OriginalClosedGeodesic.exists_full_axis_frame
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover) :
    ∃ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      M.halfPlaneCover '' range (fun r : ℝ => Q • imaginaryAxisParam r) = range q.curve := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨A, hAΓ, hcov, hA, htA⟩ := q.exists_actual_hyperbolic_cover hp
  obtain ⟨S, k, hk, hk1, hn, _⟩ := realSLMobius_hyperbolic_normalizer A hA htA
  have haxis := hHyperbolicAxis_normalizer_carrier A hA htA S k hk hk1 hn
  have hrange : range (fun r : ℝ => S⁻¹ • imaginaryAxisParam r) =
      (hHyperbolicAxis A hA htA).carrier := by
    rw [translated_imaginaryAxisParam_range, HalfPlaneLine.realGLMap_carrier]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [haxis]
      change (S • (S⁻¹ • w) : ℍ).re = 0
      rwa [smul_inv_smul]
    · intro hz
      rw [haxis] at hz
      exact ⟨S • z, hz, inv_smul_smul S z⟩
  refine ⟨S⁻¹, ?_⟩
  rw [hrange]
  exact (q.trace_eq_axis_image_of_covers hp A hAΓ hA htA hcov).symm

theorem OriginalClosedGeodesic.complete_lift_lines_hDisjoint_of_disjoint_traces
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hdis : Disjoint (range q.curve) (range r.curve))
    (L K : HalfPlaneLine)
    (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (hK : M.halfPlaneCover '' K.carrier ⊆ range r.curve) : L.HDisjoint K := by
  obtain ⟨z, _, hz, _, _⟩ := L.exists_two_points
  obtain ⟨w, _, hw, _, _⟩ := K.exists_two_points
  obtain ⟨A, hA, htA, hAdeck, _, hzA, hAtrace⟩ :=
    q.exists_actual_axis_through_lift z (hL ⟨z, hz, rfl⟩)
  obtain ⟨B, hB, htB, hBdeck, _, hwB, hBtrace⟩ :=
    r.exists_actual_axis_through_lift w (hK ⟨w, hw, rfl⟩)
  have heL : L = hHyperbolicAxis A hA htA :=
    q.complete_lift_line_unique hq L _ z hz hzA hL (by rw [← hAtrace])
  have heK : K = hHyperbolicAxis B hB htB :=
    r.complete_lift_line_unique hr K _ w hw hwB hK (by rw [← hBtrace])
  rw [heL, heK]
  apply M.axes_hDisjoint_of_disjoint_projected_images A B hAdeck hBdeck hA hB htA htB
  rwa [← hAtrace, ← hBtrace]

end LowDimensionalTopology.Geometry.Surfaces
