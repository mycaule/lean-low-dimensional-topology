/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.LocalTrace

/-! A genuine periodic local geodesic trace identifies the actual chosen
closed geodesic in its full free homotopy class. Only continuous local
injectivity and actual line germs in the given covering lift are required.
No local-minimality, speed, or differentiability certificate is imposed on
the periodic curve. The unchanged full period determines the deck matrix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- The actual loop traversing one complete period of a continuous curve. -/
def periodicCurveLoop {X : Type*} [TopologicalSpace X]
    (α : C(ℝ, X)) (hperiod : Function.Periodic α 1) : LiZhongQC.Loop X :=
  ⟨α 0,
    { toContinuousMap := ⟨fun t => α (t : ℝ), α.continuous.comp continuous_subtype_val⟩
      source' := rfl
      target' := by simpa only [Set.Icc.coe_one, zero_add] using hperiod 0 }⟩

/-- Actual local line germs for the same native lift, the unchanged full
period, and full free homotopy identify the whole selected geodesic trace.
The ambient hyperbolic surface need not be compact. -/
theorem periodic_locally_geodesic_trace_eq_original
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}
    (α : C(ℝ, X)) (hperiod : Function.Periodic α 1)
    (hinj : IsLocallyInjective α) (f : C(ℝ, ℍ))
    (hproj : ∀ t : ℝ, M.halfPlaneCover (f t) = α t)
    (hloc : ∀ t : ℝ, ∃ S : Set ℍ,
      IsHalfPlaneHLine S ∧ ∀ᶠ u in 𝓝 t, f u ∈ S)
    (r : OriginalClosedGeodesic M)
    (hfree : LiZhongQC.FreelyHomotopic (periodicCurveLoop α hperiod) r.toLoop) :
    range α = range r.curve := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := r.exists_actual_hyperbolic_cover hp
  have hfinj : IsLocallyInjective f := by
    intro x
    obtain ⟨U, hUopen, hxU, hUinj⟩ := hinj x
    refine ⟨U, hUopen, hxU, ?_⟩
    intro s hs t ht he
    apply hUinj hs ht
    exact (hproj s).symm.trans ((congrArg M.halfPlaneCover he).trans (hproj t))
  obtain ⟨S, hS, hfS⟩ := exists_hLine_containing_range_of_locally_geodesic_arcs hfinj hloc
  let d : C(I, ℍ) := ⟨fun t => f (t : ℝ), f.continuous.comp continuous_subtype_val⟩
  have hd (t : I) : M.halfPlaneCover (d t) = (periodicCurveLoop α hperiod).2 t := hproj t
  obtain ⟨C, hC, hend⟩ := LiZhongQC.s30a_fh_fwd hp hAΓ hcov (LiZhongQC.s30b_fh_symm hfree) d hd
  change f 1 = (C * A * C⁻¹) • f 0 at hend
  let η : ℝ → ℍ := fun t => C⁻¹ • f t
  have hηcont : Continuous η := (continuous_const_smul C⁻¹).comp f.continuous
  have hηproj (t : ℝ) : M.halfPlaneCover (η t) = α t := by
    change M.halfPlaneCover (C⁻¹ • f t) = α t
    rw [LiZhongQC.s30a_p_smul hp (Γ.inv_mem hC), hproj]
  have hηend : η 1 = A • η 0 := by
    change C⁻¹ • f 1 = A • (C⁻¹ • f 0)
    rw [hend]
    simp only [mul_smul, inv_smul_smul]
  have hηperiod : ∀ t : ℝ, η (t + 1) = A • η t := by
    have hwhole : (fun t : ℝ => η (t + 1)) = (fun t => A • η t) := by
      apply hp.1.eq_of_comp_eq
        (hηcont.comp (continuous_id.add continuous_const))
        ((continuous_const_smul A).comp hηcont) ?_ 0 ?_
      · funext t
        change M.halfPlaneCover (η (t + 1)) = M.halfPlaneCover (A • η t)
        rw [hηproj, LiZhongQC.s30a_p_smul hp hAΓ, hηproj, hperiod t]
      · change η (0 + 1) = A • η 0
        simpa only [zero_add] using hηend
    exact fun t => congrFun hwhole t
  have hηinj : IsLocallyInjective η := by
    intro x
    obtain ⟨U, hUopen, hxU, hUinj⟩ := hfinj x
    refine ⟨U, hUopen, hxU, ?_⟩
    intro s hs t ht' he
    apply hUinj hs ht'
    exact (isometry_smul ℍ C⁻¹).injective he
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hS
  obtain ⟨N, hN⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
    (show Isometry (fun z : ℍ => C⁻¹ • z) from isometry_smul ℍ C⁻¹) L
  have hηN : range η ⊆ N.carrier := by
    rintro _ ⟨t, rfl⟩
    rw [← hN]
    exact ⟨f t, hL.symm ▸ hfS (mem_range_self t), rfl⟩
  have htrace := equivariant_arc_projected_trace_eq_axis hp A hAΓ hA ht
    hηcont hηinj N.isHLine hηN 1 hηperiod
  have heq : M.halfPlaneCover ∘ η = α := funext hηproj
  have hαaxis : range α = M.halfPlaneCover '' (hHyperbolicAxis A hA ht).carrier := by
    simpa only [heq] using htrace
  exact hαaxis.trans (r.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov).symm

/-- A continuous map injective on the source cuff trace identifies the
chosen target cuff as soon as its actual native lift has local line germs.
Neither global injectivity of the map nor local minimality of its image is assumed. -/
theorem OriginalClosedGeodesic.mapped_trace_eq_of_local_lift
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (F : X → Y) (hF : Continuous F) (hFi : InjOn F (range q.curve))
    (f : C(ℝ, ℍ)) (hproj : ∀ t : ℝ, N.halfPlaneCover (f t) = F (q.curve t))
    (hloc : ∀ t : ℝ, ∃ L : Set ℍ,
      IsHalfPlaneHLine L ∧ ∀ᶠ u in 𝓝 t, f u ∈ L)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨F q.toLoop.1, q.toLoop.2.map hF⟩ r.toLoop) :
    F '' range q.curve = range r.curve := by
  let α : C(ℝ, Y) := ⟨F ∘ q.curve, hF.comp q.continuous⟩
  have hperiod : Function.Periodic α 1 := fun t => congrArg F (q.periodic t)
  have hinj : IsLocallyInjective α := by
    intro x
    obtain ⟨_hc, hlocal⟩ := q.locallyMinimizing
    obtain ⟨_U, a, b, _hUopen, _hxU, hax, hxb, _hU, hinj, _hmin⟩ := hlocal x
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hax, hxb⟩, ?_⟩
    intro s hs t ht he
    exact hinj hs ht (hFi (mem_range_self s) (mem_range_self t) he)
  have hαfree : LiZhongQC.FreelyHomotopic (periodicCurveLoop α hperiod) r.toLoop :=
    LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_of_eq (fun _ => rfl)) hfree
  have hh := periodic_locally_geodesic_trace_eq_original α hperiod hinj f hproj hloc r hαfree
  change range (F ∘ q.curve) = range r.curve at hh
  rwa [range_comp] at hh

end LowDimensionalTopology.Geometry.Surfaces
