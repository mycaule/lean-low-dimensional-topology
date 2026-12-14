/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMetricGeodesicLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCircleImage
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicDeckGeodesic
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.FreeInvariantLine
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedGeodesicExistence

/-! The actual metric geodesic-circle predicate produces a genuine original
closed geodesic in every matching whole hyperbolic model, on the same trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller

private theorem not_nullhomotopic_of_same_embedded_range
    {X : Type} [TopologicalSpace X] [T2Space X]
    (c : EssentialSimpleCircle X) (r : C(Circle, X)) (hr : Function.Injective r)
    (htrace : range r = range c.val) : ¬ r.Nullhomotopic := by
  let ec : Circle ≃ₜ range c.val := c.isClosedEmbedding.isEmbedding.toHomeomorph
  let er : Circle ≃ₜ range r := (r.continuous.isClosedEmbedding hr).isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle := ec.trans ((Homeomorph.setCongr htrace.symm).trans er.symm)
  have he : r.comp (ContinuousMap.ofClass e) = c.val := by
    ext z
    exact congrArg Subtype.val (er.apply_symm_apply ((Homeomorph.setCongr htrace.symm) (ec z)))
  intro h
  apply c.property.2
  rw [← he]
  exact h.comp_left (ContinuousMap.ofClass e)

private theorem invariant_line_of_equivariant_arc
    (D : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℍ)
    (hinj : IsLocallyInjective f) (L : HalfPlaneLine) (hfL : range f ⊆ L.carrier)
    (hperiod : ∀ t : ℝ, f (t + 1) = D • f t) :
    (fun z : ℍ => D • z) '' L.carrier = L.carrier := by
  obtain ⟨N, hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (isometry_smul ℍ D) L
  obtain ⟨U, hUopen, hzeroU, hUinj⟩ := hinj 0
  obtain ⟨eps, heps, hsub⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hzeroU)
  have hhalf : eps / 2 ∈ U := by
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos heps)]
    linarith
  have hne : f 0 ≠ f (eps / 2) := by
    intro he
    have hh := hUinj hzeroU hhalf he
    linarith
  have himage (t : ℝ) : f t ∈ (fun z : ℍ => D • z) '' L.carrier := by
    refine ⟨f (t - 1), hfL (mem_range_self _), ?_⟩
    simpa only [sub_add_cancel] using (hperiod (t - 1)).symm
  exact hN.trans (isHLine_eq_of_two_points N.isHLine L.isHLine hne
    (hN ▸ himage 0) (hN ▸ himage (eps / 2))
    (hfL (mem_range_self 0)) (hfL (mem_range_self (eps / 2))))

/-- A genuine locally constant-speed essential circle is the same whole
trace as an original native closed geodesic, with no compactness assumption. -/
theorem exists_originalClosedGeodesic_of_locally_scaled_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (c : EssentialSimpleCircle X)
    (r : C(Circle, X)) (hrinj : Function.Injective r) (hrange : range r = range c.val)
    (ell : ℝ) (hell : 0 < ell)
    (hlocal : ∀ x : ℝ, ∃ eps : ℝ, 0 < eps ∧
      ∀ s ∈ Ioo (x - eps) (x + eps), ∀ t ∈ Ioo (x - eps) (x + eps),
        M.distance (r (Circle.exp (2 * Real.pi * s))) (r (Circle.exp (2 * Real.pi * t))) =
          ell * |s - t|) :
    ∃ q : OriginalClosedGeodesic M, range q.curve = range c.val := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  have hrnon : ¬ r.Nullhomotopic := not_nullhomotopic_of_same_embedded_range c r hrinj hrange
  let α : ℝ → X := fun t => r (Circle.exp (2 * Real.pi * t))
  have hαcont : Continuous α := r.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hαperiod : Function.Periodic α 1 := by
    intro t
    change r (Circle.exp (2 * Real.pi * (t + 1))) = r (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨z, hz⟩ := M.halfPlaneCover_surjective (α 0)
  obtain ⟨f, ⟨_hf0, hpf⟩, _hunique⟩ :=
    hp.1.existsUnique_continuousMap_lifts ⟨α, hαcont⟩ 0 z hz
  have hproj (t : ℝ) : M.halfPlaneCover (f t) = α t := congrFun hpf t
  have hlocalM : ∀ x : ℝ, ∃ eps : ℝ, 0 < eps ∧
      ∀ s ∈ Ioo (x - eps) (x + eps), ∀ t ∈ Ioo (x - eps) (x + eps),
        M.distance (α s) (α t) = ell * |s - t| := hlocal
  obtain ⟨hfinj, L, hfL⟩ := exists_hLine_of_locally_scaled_distance f ell hell
    (M.lift_locally_scaled_distance α f hproj ell hlocalM)
  have hp01 : M.halfPlaneCover (f 0) = M.halfPlaneCover (f 1) := by
    rw [hproj, hproj]
    simpa only [zero_add] using (hαperiod 0).symm
  obtain ⟨D, hDΓ, hD0⟩ := (hp.2.2.2 (f 0) (f 1)).mp hp01
  have hperiod : ∀ t : ℝ, f (t + 1) = D • f t := by
    have he : (fun t : ℝ => f (t + 1)) = (fun t => D • f t) := by
      apply hp.1.eq_of_comp_eq (f.continuous.comp (continuous_id.add continuous_const))
        ((continuous_const_smul D).comp f.continuous) ?_ 0 ?_
      · funext t
        change M.halfPlaneCover (f (t + 1)) = M.halfPlaneCover (D • f t)
        rw [hproj, LiZhongQC.s30a_p_smul hp hDΓ, hproj, hαperiod]
      · change f (0 + 1) = D • f 0
        simpa only [zero_add] using hD0.symm
    exact congrFun he
  have hcov : LiZhongQC.Covers M.halfPlaneCover D (circleRepresentativeLoop r) := by
    refine ⟨f, f.continuous.continuousOn, ?_, hD0.symm⟩
    intro t ht
    rw [Path.extend_apply _ ht, hproj]
    change r (Circle.exp (2 * Real.pi * t)) = r (Circle.expLoop ⟨t, ht⟩)
    rw [Circle.expLoop_apply]
  have hD : realSLMobius D ≠ 1 := by
    intro he
    apply hrnon
    apply (circleRepresentativeLoop_null_iff r).mp
    apply nullHomotopic_of_trivial_cover hp hDΓ hcov
    intro w
    simpa [he] using (realSLMobius_action D w).symm
  have hDL := invariant_line_of_equivariant_arc D f hfinj L hfL hperiod
  have ht := realSL_trace_sq_gt_four_of_free_invariant_line (LiZhongQC.s27g_actsFreely hp)
    D hDΓ hD L hDL
  obtain ⟨q, _hqcov, hqtrace, _hqunique⟩ := M.exists_original_closed_geodesic_of_hyperbolic_deck
    D ((hΓ D).mp hDΓ) hD ht
  have haxis : range α = M.halfPlaneCover '' (hHyperbolicAxis D hD ht).carrier := by
    have hh := equivariant_arc_projected_trace_eq_axis hp D hDΓ hD ht f.continuous hfinj
      L.isHLine hfL 1 hperiod
    rwa [show M.halfPlaneCover ∘ f = α from funext hproj] at hh
  have hαrange : range α = range r := by
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨w, rfl⟩
      obtain ⟨t, ht⟩ := Circle.exp_surjective w
      refine ⟨t / (2 * Real.pi), ?_⟩
      change r (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = r w
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ht]
  exact ⟨q, hqtrace.trans (haxis.symm.trans (hαrange.trans hrange))⟩

/-- Keep the literal given circle image when passing from the original
complete point metric to its matching native hyperbolic model. -/
theorem exists_originalClosedGeodesic_of_metric_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, G.metric.dist x y = M.distance x y)
    (c : EssentialSimpleCircle X) (hc : OriginalGeodesicCircleImage G c.val) :
    ∃ q : OriginalClosedGeodesic M, range q.curve = range c.val := by
  obtain ⟨r, hrinj, hrange, ell, hell, hlocal⟩ := hc
  apply exists_originalClosedGeodesic_of_locally_scaled_circle M c r hrinj hrange ell hell
  intro x
  obtain ⟨eps, heps, hd⟩ := hlocal x
  refine ⟨eps, heps, ?_⟩
  intro s hs t ht
  exact (hmetric _ _).symm.trans (hd s hs t ht)

end LowDimensionalTopology.Geometry.Surfaces
