/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimplePrimitiveGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicPrimitivity
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedGeodesicLengthReversal
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.CommutatorGeometry
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller

private theorem original_period_covers_congr_path
    {X : Type} [TopologicalSpace X] {p : ℍ → X}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (α β : LiZhongQC.Loop X)
    (he : ∀ t : I, α.2 t = β.2 t) (hc : LiZhongQC.Covers p A α) :
    LiZhongQC.Covers p A β := by
  obtain ⟨γ, hγ, hproj, hend⟩ := hc
  refine ⟨γ, hγ, ?_, hend⟩
  intro t ht
  rw [hproj t ht, Path.extend_apply _ ht, Path.extend_apply _ ht]
  exact he ⟨t, ht⟩

private theorem original_simple_period_exists_covered_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hc : LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∨
      LiZhongQC.Covers M.halfPlaneCover A ⟨q.toLoop.1, q.toLoop.2.symm⟩) :
    ∃ c : C(Circle, X), Function.Injective c ∧
      LiZhongQC.Covers M.halfPlaneCover A (circleRepresentativeLoop c) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  have hexp (t : I) : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
    simp only [div_one]
  rcases hc with hc | hc
  · let c : C(Circle, X) :=
      ⟨fun w => q.periodic.lift (e.symm w), hcont.comp e.symm.continuous⟩
    refine ⟨c, hq.comp e.symm.injective, ?_⟩
    apply original_period_covers_congr_path A q.toLoop _ ?_ hc
    intro t
    change q.curve (t : ℝ) = q.periodic.lift (e.symm (Circle.expLoop t))
    simpa only [← hexp t, e.symm_apply_apply] using (q.periodic.lift_coe (t : ℝ)).symm
  · let c : C(Circle, X) :=
      ⟨fun w => q.periodic.lift (-e.symm w), hcont.comp (continuous_neg.comp e.symm.continuous)⟩
    have hcInj : Function.Injective c := by
      intro x y hxy
      exact e.symm.injective (neg_injective (hq hxy))
    refine ⟨c, hcInj, ?_⟩
    apply original_period_covers_congr_path A ⟨q.toLoop.1, q.toLoop.2.symm⟩ _ ?_ hc
    intro t
    change q.curve (1 - (t : ℝ)) = q.periodic.lift (-e.symm (Circle.expLoop t))
    rw [← hexp t, e.symm_apply_apply]
    change q.curve (1 - (t : ℝ)) = q.periodic.lift ((-(t : ℝ) : ℝ) : AddCircle (1 : ℝ))
    rw [q.periodic.lift_coe]
    have hh := q.periodic (-(t : ℝ))
    exact (congrArg q.curve (show 1 - (t : ℝ) = -(t : ℝ) + 1 by ring)).trans hh

/-- An unoriented simple original cuff and a specified actual full-period
matrix produce a coherently oriented original cuff with the same entire
trace and full BV length. The original surface and matrix are unchanged. -/
theorem OriginalClosedGeodesic.exists_oriented_full_period
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hc : LiZhongQC.Covers M.halfPlaneCover A q.toLoop ∨
      LiZhongQC.Covers M.halfPlaneCover A ⟨q.toLoop.1, q.toLoop.2.symm⟩) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      LiZhongQC.Covers M.halfPlaneCover A r.toLoop ∧
      range r.curve = range q.curve ∧ r.length = q.length := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓ : A ∈ Γ := (hΓ A).mpr hdeck
  obtain ⟨c, hcInj, hcov⟩ := original_simple_period_exists_covered_circle q hq A hc
  have hs := Fuchsian.isSimple_of_covers_embeddedCircle hp c hcInj A hAΓ hA ht hcov
  have hprim := Fuchsian.isPrimitive_of_covers_embeddedCircle hp c hcInj A hAΓ hA ht hcov
  obtain ⟨r, hrcov, hr⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hp A hAΓ hA ht hs hprim
  have hrtrace := r.trace_eq_axis_image_of_covers hp A hAΓ hA ht hrcov
  have hrlen := r.length_eq_translationLength_of_covers hp A hAΓ ht hrcov
  refine ⟨r, hr, hrcov, ?_, ?_⟩
  · rcases hc with hc | hc
    · exact hrtrace.trans (q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hc).symm
    · have hci : LiZhongQC.Covers M.halfPlaneCover A⁻¹ q.toLoop := by
        simpa only [Path.symm_symm] using covers_reverse hc
      have hi : realSLMobius A⁻¹ ≠ 1 := by rw [map_inv]; exact inv_ne_one.mpr hA
      have hti : 4 < (Matrix.trace (A⁻¹).val) ^ 2 := by rw [hSL_trace_inverse]; exact ht
      have htrace := q.trace_eq_axis_image_of_covers hp A⁻¹ (Γ.inv_mem hAΓ) hi hti hci
      rw [hHyperbolicAxis_inverse A hA ht] at htrace
      exact hrtrace.trans htrace.symm
  · rcases hc with hc | hc
    · exact hrlen.trans (q.length_eq_translationLength_of_covers hp A hAΓ ht hc).symm
    · have hci : LiZhongQC.Covers M.halfPlaneCover A⁻¹ q.toLoop := by
        simpa only [Path.symm_symm] using covers_reverse hc
      have hti : 4 < (Matrix.trace (A⁻¹).val) ^ 2 := by rw [hSL_trace_inverse]; exact ht
      have hlen := q.length_eq_translationLength_of_covers hp A⁻¹ (Γ.inv_mem hAΓ) hti hci
      rw [hSL_translationLength_inverse] at hlen
      exact hrlen.trans hlen.symm

end LowDimensionalTopology.Geometry.Surfaces
