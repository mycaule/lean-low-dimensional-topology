module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneCoverMetric
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

/-!
# The original geodesic-circle predicate from an actual simple closed geodesic

The genuine arclength coordinate, divided by the full original length, is a
continuous strictly monotone degree-one lift. Mathlib supplies its surjectivity
and invertibility. Its actual circle homeomorphism reparametrizes the same
full original trace, preserving simplicity. The native unit-speed axis and
actual locally isometric covering prove the required local constant-speed
circle distance. No regularity or constant speed of the original given clock
is assumed. The result is consumed by OriginalGeodesicCircleImage for the
same original matching point metric.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

private theorem unitCircleLiftPeriodic (u : CircleDeg1Liftˣ) :
    Function.Periodic (fun t : ℝ => (u t : AddCircle (1 : ℝ))) 1 := by
  intro t
  change (u (t + 1) : AddCircle (1 : ℝ)) = (u t : AddCircle (1 : ℝ))
  rw [show u (t + 1) = u t + 1 from (u : CircleDeg1Lift).map_add_one t]
  simp

private def unitCircleLift (u : CircleDeg1Liftˣ) : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
  (unitCircleLiftPeriodic u).lift

private theorem unitCircleLift_coe (u : CircleDeg1Liftˣ) (t : ℝ) :
    unitCircleLift u t = (u t : AddCircle (1 : ℝ)) := rfl

private def unitCircleLiftHomeomorph (u : CircleDeg1Liftˣ) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun := unitCircleLift u
  invFun := unitCircleLift u⁻¹
  left_inv a := by
    refine Quotient.inductionOn a ?_
    intro t
    rw [unitCircleLift_coe, unitCircleLift_coe, CircleDeg1Lift.units_inv_apply_apply]
  right_inv a := by
    refine Quotient.inductionOn a ?_
    intro t
    rw [unitCircleLift_coe, unitCircleLift_coe, CircleDeg1Lift.units_apply_inv_apply]
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun t : ℝ => (u t : AddCircle (1 : ℝ)))
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (CircleDeg1Lift.toOrderIso u).toHomeomorph.continuous
  continuous_invFun := by
    apply continuous_coinduced_dom.mpr
    change Continuous (fun t : ℝ => ((u⁻¹ : CircleDeg1Liftˣ) t : AddCircle (1 : ℝ)))
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (CircleDeg1Lift.toOrderIso u⁻¹).toHomeomorph.continuous

set_option backward.isDefEq.respectTransparency false in
/-- Every actual simple original closed geodesic has a genuine constant-speed
circle parameter with the same full trace. Its given original clock is not
assumed constant speed. -/
theorem OriginalClosedGeodesic.exists_constantSpeed_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : C(Circle, X), Function.Injective c ∧ range c = range q.curve ∧
      ∃ ell : ℝ, 0 < ell ∧
        letI := M.metricSpace
        ∀ t : ℝ, ∃ eps : ℝ, 0 < eps ∧
          ∀ s ∈ Ioo (t - eps) (t + eps), ∀ u ∈ Ioo (t - eps) (t + eps),
            dist (c (Circle.exp (2 * Real.pi * s))) (c (Circle.exp (2 * Real.pi * u))) =
              ell * |s - u| := by
  let := M.metricSpace
  obtain ⟨γ, κ, hγ, hκcont, hκmono, hpoint, hκperiod⟩ := q.exists_actual_arclength_coordinate
  let ell := q.length.toReal
  have hell : 0 < ell := q.length_toReal_pos
  let F : CircleDeg1Lift := {
    toOrderHom := ⟨fun t => κ t / ell, fun s t hst =>
      div_le_div_of_nonneg_right (hκmono.monotone hst) hell.le⟩
    map_add_one' := by
      intro t
      change κ (t + 1) / ell = κ t / ell + 1
      rw [hκperiod]
      change (κ t + ell) / ell = _
      rw [add_div, div_self hell.ne'] }
  have hFc : Continuous F := hκcont.div_const ell
  have hFmono : StrictMono F := fun _ _ hst => div_lt_div_of_pos_right (hκmono hst) hell
  have hFunit : IsUnit F := CircleDeg1Lift.isUnit_iff_bijective.mpr
    ⟨hFmono.injective, F.continuous_iff_surjective.mp hFc⟩
  let v := hFunit.unit
  have hv : (v : CircleDeg1Lift) = F := hFunit.unit_spec
  let e : Circle ≃ₜ AddCircle (1 : ℝ) :=
    (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm.trans (unitCircleLiftHomeomorph v⁻¹)
  let qc : C(AddCircle (1 : ℝ), X) :=
    ⟨q.periodic.lift, continuous_coinduced_dom.mpr q.continuous⟩
  let c : C(Circle, X) := qc.comp (ContinuousMap.ofClass e)
  have hcinj : Function.Injective c := hq.comp e.injective
  have hrange : range c = range q.curve := by
    apply subset_antisymm
    · rintro x ⟨a, rfl⟩
      change qc (e a) ∈ range q.curve
      generalize e a = b
      refine Quotient.inductionOn b ?_
      intro t
      exact ⟨t, rfl⟩
    · rintro x ⟨t, rfl⟩
      obtain ⟨a, ha⟩ := e.surjective (t : AddCircle (1 : ℝ))
      exact ⟨a, congrArg qc ha⟩
  have hcircle (t : ℝ) :
      AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) (t : AddCircle (1 : ℝ)) =
        Circle.exp (2 * Real.pi * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  have hclock (t : ℝ) : c (Circle.exp (2 * Real.pi * t)) = M.halfPlaneCover (γ (ell * t)) := by
    have he : e (Circle.exp (2 * Real.pi * t)) =
        ((v⁻¹ : CircleDeg1Liftˣ) t : AddCircle (1 : ℝ)) := by
      change unitCircleLiftHomeomorph v⁻¹
        ((AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).symm (Circle.exp (2 * Real.pi * t))) = _
      rw [← hcircle, Homeomorph.symm_apply_apply]
      rfl
    have hFt : F ((v⁻¹ : CircleDeg1Liftˣ) t) = t := by
      rw [← hv]
      exact CircleDeg1Lift.units_apply_inv_apply v t
    have hκt : κ ((v⁻¹ : CircleDeg1Liftˣ) t) = ell * t := by
      change κ ((v⁻¹ : CircleDeg1Liftˣ) t) / ell = t at hFt
      exact (div_eq_iff hell.ne').mp hFt |>.trans (mul_comm t ell)
    change qc (e (Circle.exp (2 * Real.pi * t))) = _
    rw [he]
    change q.curve ((v⁻¹ : CircleDeg1Liftˣ) t) = _
    rw [← hpoint, hκt]
  refine ⟨c, hcinj, hrange, ell, hell, ?_⟩
  intro t
  obtain ⟨r, hr, hd⟩ := M.exists_halfPlaneCover_isometryOn_ball (γ (ell * t))
  have hα : Continuous (fun s : ℝ => γ (ell * s)) := hγ.1.continuous.comp (continuous_const.mul continuous_id)
  have hnhds : (fun s : ℝ => γ (ell * s)) ⁻¹' Metric.ball (γ (ell * t)) r ∈ 𝓝 t :=
    hα.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  have hevent : ∀ᶠ s : ℝ in 𝓝 t, γ (ell * s) ∈ Metric.ball (γ (ell * t)) r := hnhds
  obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ := hevent.exists_Ioo_subset
  let eps := min (t - a) (b - t)
  have heps : 0 < eps := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
  refine ⟨eps, heps, ?_⟩
  intro s hs u hu
  have hsab : s ∈ Ioo a b := by
    have h₁ := min_le_left (t - a) (b - t)
    have h₂ := min_le_right (t - a) (b - t)
    dsimp only [eps] at hs
    constructor <;> linarith [hs.1, hs.2]
  have huab : u ∈ Ioo a b := by
    have h₁ := min_le_left (t - a) (b - t)
    have h₂ := min_le_right (t - a) (b - t)
    dsimp only [eps] at hu
    constructor <;> linarith [hu.1, hu.2]
  rw [hclock, hclock]
  change M.distance _ _ = _
  rw [hd _ (hsub hsab) _ (hsub huab), hγ.1.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hell]

set_option backward.isDefEq.respectTransparency false in
/-- A genuine simple original geodesic trace satisfies the original
geodesic-circle predicate in every matching original point metric. -/
theorem originalGeodesicCircleImage_of_simple_originalGeodesic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (c : C(Circle, X)) (htrace : range c = range q.curve) :
    OriginalGeodesicCircleImage G c := by
  let := G.metric.replaceTopology G.topology_eq
  obtain ⟨r, hrinj, hrtrace, ell, hell, hlocal⟩ := q.exists_constantSpeed_circle hq
  refine ⟨r, hrinj, hrtrace.trans htrace.symm, ell, hell, ?_⟩
  intro t
  obtain ⟨eps, heps, hd⟩ := hlocal t
  refine ⟨eps, heps, ?_⟩
  intro s hs u hu
  exact (hmetric _ _).trans (hd s hs u hu)

end LowDimensionalTopology.Geometry.Surfaces
