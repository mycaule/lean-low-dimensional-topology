/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisSimplicity
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCircleAxisSimplicity
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- An actual SL change of the original full covering coordinate produces
the coherently conjugated period as a simple original geodesic in the new
model. The same underlying surface, whole cuff trace, and full BV length
are retained; no cross-model length certificate is supplied. -/
theorem OriginalClosedGeodesic.exists_SL_coordinate_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (N : HyperbolicSurfaceModel R) (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    ∃ r : OriginalClosedGeodesic N,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      LiZhongQC.Covers N.halfPlaneCover (U * A * U⁻¹) r.toLoop ∧
      range r.curve = range q.curve ∧ r.length = q.length := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓ : A ∈ Γ := (hΓ A).mpr hdeck
  have hpN : LiZhongQC.IsUniformization (LiZhongQC.conjGroup Γ U) N.halfPlaneCover := by
    have he : N.halfPlaneCover = LiZhongQC.adjustProjection M.halfPlaneCover U := funext hcover
    rw [he]
    exact LiZhongQC.adjustProjection_isUniformization hp U
  have hs := q.isSimple_of_covers_of_circle_injective hp hq A hAΓ hA ht hcov
  have hprim := q.isPrimitive_of_covers_of_circle_injective hp hq A hAΓ hA ht hcov
  let B := U * A * U⁻¹
  have hBΓ : B ∈ LiZhongQC.conjGroup Γ U := LiZhongQC.s30l_mem_conjGroup.mpr ⟨A, hAΓ, rfl⟩
  have hB : realSLMobius B ≠ 1 := hSL_nontrivial_conjugation A U hA
  have htB : 4 < (Matrix.trace B.val) ^ 2 := by dsimp only [B]; rwa [hSL_trace_conjugation]
  have hsB : IsSimple ((LiZhongQC.conjGroup Γ U).map realSLMobius) (realSLMobius B) := by
    rw [circleCover_projective_conjugate_group]
    dsimp only [B]
    simp only [map_mul, map_inv]
    exact (isSimple_conjugation (Γ.map realSLMobius) (realSLMobius A) (realSLMobius U)).mpr hs
  have hprimB : IsPrimitive ((LiZhongQC.conjGroup Γ U).map realSLMobius) (realSLMobius B) := by
    rw [circleCover_projective_conjugate_group]
    dsimp only [B]
    simp only [map_mul, map_inv]
    exact (isPrimitive_conjugation_iff (Γ.map realSLMobius) (realSLMobius A) (realSLMobius U)).mpr hprim
  obtain ⟨r, hrcov, hr⟩ := N.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpN B hBΓ hB htB hsB hprimB
  have hqtrace := q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov
  have hrtrace := r.trace_eq_axis_image_of_covers hpN B hBΓ hB htB hrcov
  have haxis : (hHyperbolicAxis B hB htB).carrier =
      (fun w : ℍ => U • w) '' (hHyperbolicAxis A hA ht).carrier := by
    rw [hHyperbolicAxis_conjugation, HalfPlaneLine.realGLMap_carrier]
    rfl
  have himage : N.halfPlaneCover '' (hHyperbolicAxis B hB htB).carrier =
      M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier := by
    rw [haxis, ← Set.image_comp]
    congr 1
    funext w
    change N.halfPlaneCover (U • w) = M.halfPlaneCover w
    rw [hcover, inv_smul_smul]
  have hrlen := r.length_eq_translationLength_of_covers hpN B hBΓ htB hrcov
  have hqlen := q.length_eq_translationLength_of_covers hp A hAΓ ht hcov
  have hlen : r.length = q.length := by
    rw [hrlen, hqlen]
    dsimp only [B]
    rw [hSL_translationLength_conjugation]
  exact ⟨r, hr, hrcov, hrtrace.trans (himage.trans hqtrace.symm), hlen⟩

end LowDimensionalTopology.Geometry.Surfaces
