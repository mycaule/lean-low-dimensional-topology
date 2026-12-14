/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffAxisSeparation
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.DisjointGeodesicEndpointBounds
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.HyperbolicHalfTurns

/-!
# Ultraparallel distinct lifts of one actual simple cuff

The actual cuff supplies a full-period hyperbolic axis through every lift.
Local uniqueness identifies each specified complete lift with that axis.
The true discrete covering group excludes a shared ideal endpoint. Positive
normalization by an actual `Q` then retains these conclusions for the
adjusted projection and its literal translated imaginary-axis parameters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- The actual complete unit-speed imaginary axis has its literal vertical
line as its range. -/
theorem imaginaryAxisParam_range :
    range imaginaryAxisParam = (HalfPlaneLine.vertical 0).carrier := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hz
    refine ⟨Real.log z.im, ?_⟩
    apply UpperHalfPlane.ext
    apply Complex.ext
    · exact hz.symm
    · exact Real.exp_log z.im_pos

/-- The actual translated imaginary-axis parameter has the full carrier
of the corresponding actual real Möbius image line. -/
theorem translated_imaginaryAxisParam_range (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    range (fun r : ℝ => B • imaginaryAxisParam r) =
      ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)).carrier := by
  rw [HalfPlaneLine.realGLMap_carrier]
  change range ((fun z : ℍ => B • z) ∘ imaginaryAxisParam) = _
  rw [range_comp, imaginaryAxisParam_range]
  rfl

/-- Translating the imaginary axis retains its actual unit-speed geodesic
parameter, including the full complete line range. -/
theorem translated_imaginaryAxisParam_isHGeodesicParam
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    IsHGeodesicParam (fun r : ℝ => B • imaginaryAxisParam r) := by
  refine ⟨(isometry_smul ℍ B).comp imaginaryAxisParam_isometry, ?_⟩
  rw [translated_imaginaryAxisParam_range]
  exact ((HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)).isHLine

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Distinct complete lifts contained in one original simple cuff are
genuinely ultraparallel, including disjoint ideal endpoints. -/
theorem OriginalClosedGeodesic.complete_lift_lines_hDisjoint
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L K : HalfPlaneLine)
    (hL : M.halfPlaneCover '' L.carrier ⊆ range q.curve)
    (hK : M.halfPlaneCover '' K.carrier ⊆ range q.curve) (hne : L ≠ K) :
    L.HDisjoint K := by
  obtain ⟨z, _z', hz, _hz', _⟩ := L.exists_two_points
  obtain ⟨w, _w', hw, _hw', _⟩ := K.exists_two_points
  obtain ⟨A, hA, htA, hAdeck, _hAcov, hzA, hAtrace⟩ :=
    q.exists_actual_axis_through_lift z (hL ⟨z, hz, rfl⟩)
  obtain ⟨B, hB, htB, hBdeck, _hBcov, hwB, hBtrace⟩ :=
    q.exists_actual_axis_through_lift w (hK ⟨w, hw, rfl⟩)
  have heL : L = hHyperbolicAxis A hA htA :=
    q.complete_lift_line_unique hq L _ z hz hzA hL (by rw [← hAtrace])
  have heK : K = hHyperbolicAxis B hB htB :=
    q.complete_lift_line_unique hq K _ w hw hwB hK (by rw [← hBtrace])
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  let F := sourceHalfPlaneFuchsianGroup (LiZhongQC.utm_x2_isFuchsian hp)
  have hAm : realSLMobius A ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨A, (hΓ A).mpr hAdeck, rfl⟩
  have hBm : realSLMobius B ∈ Γ.map realSLMobius :=
    Subgroup.mem_map.mpr ⟨B, (hΓ B).mpr hBdeck, rfl⟩
  refine ⟨hne, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro ξ hξL hξK
    rw [heL] at hξL
    rw [heK] at hξK
    have he := discrete_realSL_hyperbolic_axes_eq_of_shared_endpoint _ F.discrete
      A B hAm hBm hA hB htA htB ξ hξL hξK
    exact hne (heL.trans (he.trans heK.symm))
  · intro u huL huK
    exact hne (q.complete_lift_line_unique hq L K u huL huK hL hK)

/-- The same genuine lift separation after the actual positive
normalization of the given model projection. -/
theorem OriginalClosedGeodesic.complete_lift_lines_hDisjoint_adjustProjection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (L K : HalfPlaneLine)
    (hL : LiZhongQC.adjustProjection M.halfPlaneCover Q '' L.carrier ⊆ range q.curve)
    (hK : LiZhongQC.adjustProjection M.halfPlaneCover Q '' K.carrier ⊆ range q.curve)
    (hne : L ≠ K) : L.HDisjoint K := by
  let L' := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  let K' := K.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  have hL' : M.halfPlaneCover '' L'.carrier ⊆ range q.curve := by
    rintro _ ⟨z, hz, rfl⟩
    rw [HalfPlaneLine.realGLMap_carrier] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hL ⟨u, hu, rfl⟩
  have hK' : M.halfPlaneCover '' K'.carrier ⊆ range q.curve := by
    rintro _ ⟨z, hz, rfl⟩
    rw [HalfPlaneLine.realGLMap_carrier] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact hK ⟨u, hu, rfl⟩
  have hne' : L' ≠ K' := by
    intro he
    have hec := congrArg HalfPlaneLine.carrier he
    rw [HalfPlaneLine.realGLMap_carrier, HalfPlaneLine.realGLMap_carrier] at hec
    exact hne (HalfPlaneLine.carrier_injective
      ((realGL_isometry (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)).injective.image_injective hec))
  have hd := q.complete_lift_lines_hDisjoint hq L' K' hL' hK' hne'
  have hLb : (Q • · : ℍ → ℍ) '' L'.carrier = L.carrier := by
    rw [HalfPlaneLine.realGLMap_carrier, image_image]
    change (fun z : ℍ => Q • (Q⁻¹ • z)) '' L.carrier = L.carrier
    simp only [smul_inv_smul, image_id']
  have hKb : (Q • · : ℍ → ℍ) '' K'.carrier = K.carrier := by
    rw [HalfPlaneLine.realGLMap_carrier, image_image]
    change (fun z : ℍ => Q • (Q⁻¹ • z)) '' K.carrier = K.carrier
    simp only [smul_inv_smul, image_id']
  exact L'.hDisjoint_realGL_image K' L K (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    (by change 0 < Q.val.det; rw [Q.property]; norm_num) hLb hKb hd

/-- Different literal translated imaginary-axis parameters in an adjusted
original cuff covering have actual ultraparallel carrier lines. -/
theorem OriginalClosedGeodesic.exists_adjusted_translated_axis_lines_hDisjoint
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ (LiZhongQC.adjustProjection M.halfPlaneCover Q))
    (htrace : range q.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier)
    (B D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : B ∈ Γ) (hD : D ∈ Γ)
    (hne : range (fun r : ℝ => B • imaginaryAxisParam r) ≠
      range (fun r : ℝ => D • imaginaryAxisParam r)) :
    ∃ L K : HalfPlaneLine,
      range (fun r : ℝ => B • imaginaryAxisParam r) = L.carrier ∧
      range (fun r : ℝ => D • imaginaryAxisParam r) = K.carrier ∧ L.HDisjoint K := by
  let := R.toRiemannAtlas.toChartedSpace
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let K := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ D)
  have hL : range (fun r : ℝ => B • imaginaryAxisParam r) = L.carrier :=
    translated_imaginaryAxisParam_range B
  have hK : range (fun r : ℝ => D • imaginaryAxisParam r) = K.carrier :=
    translated_imaginaryAxisParam_range D
  refine ⟨L, K, hL, hK, ?_⟩
  apply q.complete_lift_lines_hDisjoint_adjustProjection hq Q L K
  · rw [← hL]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [LiZhongQC.s30a_p_smul hp hB, htrace]
    exact ⟨imaginaryAxisParam r, rfl, rfl⟩
  · rw [← hK]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [LiZhongQC.s30a_p_smul hp hD, htrace]
    exact ⟨imaginaryAxisParam r, rfl, rfl⟩
  · intro he
    exact hne (hL.trans ((congrArg HalfPlaneLine.carrier he).trans hK.symm))

/-- Every distance sublevel of two different actual translated normalized
cuff lifts has a uniform bound on both literal real endpoint parameters. -/
theorem OriginalClosedGeodesic.adjusted_translated_axis_sublevel_parameters_bounded
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ (LiZhongQC.adjustProjection M.halfPlaneCover Q))
    (htrace : range q.curve = LiZhongQC.adjustProjection M.halfPlaneCover Q ''
      (HalfPlaneLine.vertical 0).carrier)
    (B D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : B ∈ Γ) (hD : D ∈ Γ)
    (hne : range (fun r : ℝ => B • imaginaryAxisParam r) ≠
      range (fun r : ℝ => D • imaginaryAxisParam r)) :
    ∀ K : ℝ, ∃ T : ℝ, ∀ u v : ℝ,
      dist (B • imaginaryAxisParam u) (D • imaginaryAxisParam v) ≤ K →
        |u| ≤ T ∧ |v| ≤ T := by
  obtain ⟨L, K, hL, hK, hd⟩ :=
    q.exists_adjusted_translated_axis_lines_hDisjoint hq Q hp htrace B D hB hD hne
  exact geodesicParams_sublevel_parameters_bounded
    (translated_imaginaryAxisParam_isHGeodesicParam B)
    (translated_imaginaryAxisParam_isHGeodesicParam D) L K hL hK hd

end LowDimensionalTopology.Geometry.Surfaces
