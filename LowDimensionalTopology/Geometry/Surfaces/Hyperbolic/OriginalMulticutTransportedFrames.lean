module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutLiftTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCrossingPeriodData

/-! Actual covering lifts transport real special-linear deck elements and
whole cuff frames. The closing frame retains the exact chosen matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem HyperbolicSurfaceModel.exists_realSL_conjugate_of_actual_cover_lift
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    {Γ Δ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hq : let := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Δ N.halfPlaneCover)
    (A : Deck) (hA : A ∈ Γ) :
    ∃ B : Deck, B ∈ Δ ∧ ∀ z : ℍ, F (A • z) = B • F z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  have hsame : N.halfPlaneCover (F UpperHalfPlane.I) =
      N.halfPlaneCover (F (A • UpperHalfPlane.I)) := by
    rw [hF, hF, LiZhongQC.s30a_p_smul hp hA]
  obtain ⟨B, hB, hBI⟩ := (hq.2.2.2 _ _).mp hsame
  have he : (fun z : ℍ => F (A • z)) = fun z : ℍ => B • F z := by
    apply N.halfPlaneCover_covering.eq_of_comp_eq
      (F.continuous.comp (continuous_const_smul A))
      ((continuous_const_smul B).comp F.continuous) ?_ UpperHalfPlane.I hBI.symm
    funext z
    change N.halfPlaneCover (F (A • z)) = N.halfPlaneCover (B • F z)
    rw [hF, LiZhongQC.s30a_p_smul hp hA, LiZhongQC.s30a_p_smul hq hB, hF]
  exact ⟨B, hB, congrFun he⟩

theorem OriginalClosedGeodesic.exists_transported_full_axis_frame
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (htrace : f '' range q.curve = range r.curve) (A : Deck)
    (hA : M.halfPlaneCover '' range (fun t : ℝ => A • imaginaryAxisParam t) ⊆ range q.curve) :
    ∃ B : Deck, F '' range (fun t : ℝ => A • imaginaryAxisParam t) =
      range (fun t : ℝ => B • imaginaryAxisParam t) := by
  let L := (HalfPlaneLine.vertical 0).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ A)
  have hL := translated_imaginaryAxisParam_range A
  obtain ⟨K, hFK, _hKtrace⟩ := q.image_complete_lift_line_of_homeomorphic_transport r hq hr f F hF
    htrace L (by rw [← hL]; exact hA)
  obtain ⟨Q, hQ⟩ := K.exists_SL_normalizer
  have hmap : (Q • · : ℍ → ℍ) '' K.carrier = (HalfPlaneLine.vertical 0).carrier := by
    have h := congrArg HalfPlaneLine.carrier hQ
    rwa [HalfPlaneLine.realGLMap_carrier] at h
  refine ⟨Q⁻¹, ?_⟩
  rw [hL, hFK, translated_imaginaryAxisParam_range, HalfPlaneLine.realGLMap_carrier,
    ← hmap, image_image]
  change K.carrier = (fun z : ℍ => Q⁻¹ • (Q • z)) '' K.carrier
  simp only [inv_smul_smul, image_id']

theorem image_multiplied_axis_frame
    (F : ℍ ≃ₜ ℍ) (D E A B : Deck)
    (hDE : ∀ z : ℍ, F (D • z) = E • F z)
    (hAB : F '' range (fun r : ℝ => A • imaginaryAxisParam r) =
      range (fun r : ℝ => B • imaginaryAxisParam r)) :
    F '' range (fun r : ℝ => (D * A) • imaginaryAxisParam r) =
      range (fun r : ℝ => (E * B) • imaginaryAxisParam r) := by
  have hmul (C G : Deck) : range (fun r : ℝ => (C * G) • imaginaryAxisParam r) =
      (C • · : ℍ → ℍ) '' range (fun r : ℝ => G • imaginaryAxisParam r) := by
    rw [← range_comp]
    congr 1
    funext r
    exact mul_smul C G (imaginaryAxisParam r)
  rw [hmul, hmul, image_image, ← hAB, image_image]
  congr 1
  funext z
  exact hDE z

end LowDimensionalTopology.Geometry.Surfaces
