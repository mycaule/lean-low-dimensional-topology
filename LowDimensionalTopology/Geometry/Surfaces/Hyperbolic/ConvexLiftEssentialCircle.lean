module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.LocallyInjectiveIntervalLoop
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.GeodesicInterpolationMetric

/-! A noninjective convex lift contains an actual essential embedded circle.
The simple-subloop extraction uses the project's credited Tau Ceti interface;
covering essentiality uses the credited Li-Zhong-QC interface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Teichmuller Mobius
open LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A convex native region whose projection identifies distinct points
contains a genuine essential topological circle in its projected image. -/
theorem HyperbolicSurfaceModel.exists_essential_circle_of_convex_lift_not_injective
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set ℍ) (hU : HConvex U)
    (hinj : ¬ InjOn M.halfPlaneCover U) :
    ∃ c : EssentialSimpleCircle X, range c.val ⊆ M.halfPlaneCover '' U := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  simp only [InjOn] at hinj
  push Not at hinj
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hinj
  let δ := halfPlaneGeodesicPath x y
  have hδinj : Function.Injective δ := by
    intro s t hst
    have hd := halfPlaneGeodesicInterpolation_dist s t x y
    change dist (δ s) (δ t) = _ at hd
    rw [hst, dist_self] at hd
    have ha : |(s : ℝ) - t| = 0 :=
      (mul_eq_zero.mp hd.symm).resolve_right (dist_ne_zero.mpr hne)
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp ha))
  let f : I → X := M.halfPlaneCover ∘ δ
  have hf : Continuous f := M.halfPlaneCover_covering.continuous.comp δ.continuous
  have hloc : IsLocallyInjective f :=
    M.halfPlaneCover_covering.isLocalHomeomorph.isLocallyInjective.comp_right
      δ.continuous hδinj
  have hfne : ¬ Function.Injective f := by
    intro hi
    have he : f 0 = f 1 := by
      change M.halfPlaneCover (δ 0) = M.halfPlaneCover (δ 1)
      rw [δ.source, δ.target]
      exact hxy
    exact zero_ne_one (hi he)
  obtain ⟨s, t, hst, hclose, hsubinj⟩ :=
    exists_simple_subinterval_loop_of_locallyInjective hf hloc hfne
  have hstR : (s : ℝ) < t := hst
  let η : Path (δ s) (δ t) := δ.subpath s t
  let β : Path (f s) (f s) :=
    { toFun := fun u => M.halfPlaneCover (η u)
      continuous_toFun := M.halfPlaneCover_covering.continuous.comp η.continuous
      source' := by rw [η.source]; rfl
      target' := by rw [η.target]; exact hclose.symm }
  have hβinj : InjOn β (Ico (0 : I) 1) := by
    intro u hu v hv huv
    have hsu : Icc.convexComb s t u ∈ Ico s t := by
      constructor
      · change (s : ℝ) ≤ (1 - (u : ℝ)) * s + u * t
        nlinarith [u.property.1]
      · change (1 - (u : ℝ)) * s + u * t < t
        have hu1 : (u : ℝ) < 1 := hu.2
        nlinarith
    have hsv : Icc.convexComb s t v ∈ Ico s t := by
      constructor
      · change (s : ℝ) ≤ (1 - (v : ℝ)) * s + v * t
        nlinarith [v.property.1]
      · change (1 - (v : ℝ)) * s + v * t < t
        have hv1 : (v : ℝ) < 1 := hv.2
        nlinarith
    have he := congrArg Subtype.val (hsubinj hsu hsv huv)
    apply Subtype.ext
    change (1 - (u : ℝ)) * s + u * t = (1 - (v : ℝ)) * s + v * t at he
    nlinarith [show (s : ℝ) < t from hst]
  have hcirclenon : ¬ β.toCircle.Nullhomotopic := by
    intro hnull
    have hfree : LiZhongQC.FreelyHomotopic ⟨f s, β⟩
        (circleRepresentativeLoop β.toCircle) := by
      apply LiZhongQC.s30b_fh_of_eq
      intro u
      change β u = β.toCircle (Circle.expLoop u)
      rw [Circle.expLoop_apply, β.toCircle_exp]
    have hnullβ : IsNullHomotopicLoop ⟨f s, β⟩ := by
      obtain ⟨a, ha⟩ := circleRepresentativeLoop_null_of_null hnull
      exact ⟨a, LiZhongQC.s30b_fh_trans hfree ha⟩
    obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
    obtain ⟨A, hA, hAs⟩ := (hp.2.2.2 (δ s) (δ t)).mp hclose
    have hcov : LiZhongQC.Covers M.halfPlaneCover A ⟨f s, β⟩ := by
      refine ⟨η.extend, η.continuous_extend.continuousOn, ?_, ?_⟩
      · intro u hu
        rw [η.extend_apply hu, β.extend_apply hu]
        rfl
      · simpa only [η.extend_one, η.extend_zero] using hAs.symm
    have hAone := (isNullHomotopicLoop_iff_cover_eq_one hp hA hcov).mp hnullβ
    have hfix : A • δ s = δ s := by
      apply halfPlaneBoundaryPoint_injective
      exact (realSLMobius_action A (δ s)).symm.trans
        (congrArg (fun a : Mobius.complexMobiusGroup =>
          a.val (halfPlaneBoundaryPoint (δ s))) hAone)
    exact hst.ne' (hδinj (hAs.symm.trans hfix))
  refine ⟨⟨β.toCircle, path_toCircle_injective_of_injOn_Ico β hβinj, hcirclenon⟩, ?_⟩
  rintro a ⟨z, rfl⟩
  obtain ⟨u, rfl⟩ := TauCeti.unitToCircle_surjective z
  rw [β.toCircle_unitToCircle]
  refine ⟨η u, ?_, rfl⟩
  exact halfPlaneGeodesicPath_mem hU hx hy _

/-- Absence of actual essential circles forces the genuine covering to be
injective on each convex lift; no compactness or surface classification is needed. -/
theorem HyperbolicSurfaceModel.injOn_convex_lift_of_no_essential_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Set ℍ) (hU : HConvex U)
    (hno : ∀ c : EssentialSimpleCircle X, ¬ range c.val ⊆ M.halfPlaneCover '' U) :
    InjOn M.halfPlaneCover U := by
  by_contra h
  obtain ⟨c, hc⟩ := M.exists_essential_circle_of_convex_lift_not_injective U hU h
  exact hno c hc

end LowDimensionalTopology.Geometry.Surfaces
