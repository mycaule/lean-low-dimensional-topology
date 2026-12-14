/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGenusAreaBound
public import LowDimensionalTopology.Geometry.Auxiliary.Measure.DiameterFromBallMeasure

/-!
# Uniform diameter of the original thick closed hyperbolic surfaces

Uniformly separated covering fibres make the actual covering injective on
fixed small balls. The original quotient area formula gives a uniform
positive measure lower bound there. Distance-level packing and the original
genus area bound then give a uniform diameter, realized by actual lifts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Auxiliary.Measure

/-- A numerical diameter bound depending only on genus and fibre separation. -/
def thickClosedSurfaceDiameterBound (g : ℕ) (δ : ℝ) : ℝ :=
  ballPackingDistanceBound (4 * Real.pi * ((g : ℝ) - 1))
    (4 * Real.pi * Real.sinh (δ / 8) ^ 2) (δ / 4)

theorem thickClosedSurfaceDiameterBound_pos (g : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < thickClosedSurfaceDiameterBound g δ :=
  ballPackingDistanceBound_pos _ _ (by positivity)

/-- Separated actual fibres give the fixed-radius native ball area lower
bound in the original surface metric. -/
theorem HyperbolicSurfaceModel.areaMeasure_closedBall_ge_of_fiber_separation
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w → z ≠ w → δ ≤ dist z w)
    (x : X) :
    letI := M.metricSpace
    ENNReal.ofReal (4 * Real.pi * Real.sinh (δ / 8) ^ 2) ≤
      M.areaMeasure (closedBall x (δ / 4)) := by
  let := M.metricSpace
  obtain ⟨z, rfl⟩ := M.halfPlaneCover_surjective x
  let V := ball z (δ / 3)
  have hVi : InjOn M.halfPlaneCover V := by
    intro u hu v hv heq
    by_contra hne
    have hδuv := hsep u v heq hne
    have htri := dist_triangle u z v
    have hu' : dist u z < δ / 3 := hu
    have hv' : dist z v < δ / 3 := by simpa only [V, mem_ball, dist_comm] using hv
    linarith
  have hVc : IsConnected V :=
    ⟨⟨z, mem_ball_self (by positivity)⟩, (hConvex_metric_ball z (δ / 3)).isPreconnected⟩
  have hsub : closedBall z (δ / 4) ⊆ V := closedBall_subset_ball (by linarith)
  have harea := M.areaMeasure_halfPlaneCover_image_subset_of_injOn V isOpen_ball hVc hVi
    (closedBall z (δ / 4)) isClosed_closedBall.measurableSet hsub
  rw [halfPlane_volume_closedBall z (δ / 4) (by positivity),
    show δ / 4 / 2 = δ / 8 by ring] at harea
  have himage : M.halfPlaneCover '' closedBall z (δ / 4) ⊆
      closedBall (M.halfPlaneCover z) (δ / 4) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (M.distance_halfPlaneCover_le u z).trans hu
  exact harea.symm.le.trans (measure_mono himage)

/-- Every distance on an original thick closed surface is bounded by
the same genus-and-thickness constant, independently of its conformal model. -/
theorem HyperbolicSurfaceModel.distance_le_genus_fiber_separation
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w → z ≠ w → δ ≤ dist z w)
    (x y : X) : M.distance x y ≤ thickClosedSurfaceDiameterBound g δ := by
  let := R.connectedSpace
  let := M.metricSpace
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hA : 0 ≤ 4 * Real.pi * ((g : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sub_nonneg.mpr (by linarith))
  have hs : 0 < Real.sinh (δ / 8) := Real.sinh_pos_iff.mpr (by positivity)
  have ha : 0 < 4 * Real.pi * Real.sinh (δ / 8) ^ 2 := by positivity
  exact dist_le_ballPackingDistanceBound M.areaMeasure _ _ _ hA ha (by positivity)
    (M.areaMeasure_univ_le_genus R hgenus)
    (M.areaMeasure_closedBall_ge_of_fiber_separation hδ hsep) x y

/-- The uniform quotient diameter is realized by an actual covering lift
of each specified target point. -/
theorem HyperbolicSurfaceModel.exists_halfPlane_lift_dist_le_genus_fiber_separation
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w → z ≠ w → δ ≤ dist z w)
    (z w : ℍ) :
    ∃ v : ℍ, M.halfPlaneCover v = M.halfPlaneCover w ∧
      dist z v ≤ thickClosedSurfaceDiameterBound g δ := by
  obtain ⟨v, hv, hd⟩ := M.exists_distance_realizing_halfPlane_lift z (M.halfPlaneCover w)
  refine ⟨v, hv, ?_⟩
  rw [← hd]
  exact M.distance_le_genus_fiber_separation R hg hgenus hδ hsep _ _

/-- One positive constant works for every original closed genus `g`
surface and every actual model whose covering fibres have separation `δ`. -/
theorem exists_uniform_closed_genus_thick_halfPlane_lift_bound
    (g : ℕ) (hg : 2 ≤ g) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (X : Type) [TopologicalSpace X] (R : ClosedRiemannSurface X), R.HasGenus g →
        ∀ M : HyperbolicSurfaceModel R.toRiemannSurface,
          (∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w → z ≠ w → δ ≤ dist z w) →
          ∀ z w : ℍ, ∃ v : ℍ,
            M.halfPlaneCover v = M.halfPlaneCover w ∧ dist z v ≤ D := by
  refine ⟨thickClosedSurfaceDiameterBound g δ, thickClosedSurfaceDiameterBound_pos g hδ, ?_⟩
  intro X _ R hgenus M hsep z w
  exact M.exists_halfPlane_lift_dist_le_genus_fiber_separation R hg hgenus hδ hsep z w

end LowDimensionalTopology.Geometry.Surfaces
