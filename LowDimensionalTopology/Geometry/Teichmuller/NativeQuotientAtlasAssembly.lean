/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticNativeStarQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuotientHalfPlaneCharts

/-! A single actual closed quotient, with compatible native hyperbolic
charts and literal original-cover inverse squares, assembled from the
same analytic and native face transports. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane Manifold MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

/-- Actual analytic and native face maps simultaneously produce the
closed target atlas, every real SL overlap, and an identity inverse square
near EACH original half-plane point over the whole compact core. -/
theorem exists_closed_native_star_quotient_atlas
    {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]
    (R : ∀ i, RiemannSurface (X i)) (M : ∀ i, HyperbolicSurfaceModel (R i))
    (G : StarGlue (Σ i, X i)) (p : (Σ i, X i) → G.M) (hp : G.QuotientConditions p)
    (hface : ∀ l, ∀ x ∈ G.d l, ∃ (s : Set (Σ i, X i)) (hs : IsOpen s), x ∈ s ∧
      RiemannAnalyticMap
        ((RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)).liftLocalHomeomorph
          (Subtype.val : s → Σ i, X i) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)) (fun z : s => G.f l z.val))
    (hnative : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, NativeHalfPlaneFiberGerm M p z (G.f l z))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    (E : G.M ≃ₜ Y) :
    ∃ (S : ClosedRiemannSurface Y) (ι : Type) (T : ι → OpenPartialHomeomorph Y ℍ),
      (∀ y, ∃ i, y ∈ (T i).source) ∧
      (∀ i (e : OriginalComplexChart S.toRiemannSurface),
        AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source) ∧
      (∀ i j y, y ∈ (T i).source → y ∈ (T j).source →
        ∃ A : SL(2, ℝ), (T j : Y → ℍ) =ᶠ[𝓝 y] (fun w => A • T i w)) ∧
      ∀ i (z : ℍ), (⟨i, (M i).halfPlaneCover z⟩ : Σ i, X i) ∈ G.K →
        ∃ j, E (p ⟨i, (M i).halfPlaneCover z⟩) ∈ (T j).source ∧
          (fun w : ℍ => T j (E (p ⟨i, (M i).halfPlaneCover w⟩))) =ᶠ[𝓝 z] id := by
  obtain ⟨V, hV, hKV, hlh, hcover, ht, B, ha⟩ :=
    exists_analytic_native_star_quotient R M G p hp hface hnative
  let C := B.liftLocalHomeomorph E.symm E.symm.isLocalHomeomorph
  have hEi : RiemannAnalyticMap C B E.symm := B.liftLocalHomeomorph_projection_analytic _ _
  have hE : RiemannAnalyticMap B C E := riemannAnalyticMap_homeomorph_symm E.symm hEi
  let S : ClosedRiemannSurface Y :=
    { toRiemannSurface := { toRiemannAtlas := C, t2Space := inferInstance, connectedSpace := inferInstance }
      compactSpace := inferInstance }
  let q : (Σ i, X i) → Y := E ∘ p
  have hqa : RiemannAnalyticMap
      ((RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)).liftLocalHomeomorph
        (Subtype.val : V → Σ i, X i) hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      C (fun z : V => q z.val) := hE.comp ha
  have hqlh : IsLocalHomeomorphOn q V := by
    intro x hx
    exact LocalHomeomorphismAt.comp (E.isLocalHomeomorph (p x)) (hlh x hx)
  have hqc : q '' V = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, hx, hpx⟩ : E.symm y ∈ p '' V := hcover.symm ▸ mem_univ _
    refine ⟨x, hx, ?_⟩
    change E (p x) = y
    rw [hpx, E.apply_symm_apply]
  have hqt : ∀ x ∈ V, ∀ y ∈ V, q x = q y → NativeHalfPlaneFiberGerm M q x y := by
    intro x hx y hy he u hu v hv
    obtain ⟨A, hA, hg⟩ := ht x hx y hy (E.injective he) u hu v hv
    exact ⟨A, hA, hg.fun_comp E⟩
  let P := nativeQuotientHalfPlaneProjection M q
  let U := nativeQuotientHalfPlaneDomain M V
  have hU := nativeQuotientHalfPlaneDomain_isOpen M V hV
  have hP := nativeQuotientHalfPlaneProjection_localHomeomorph M q V hqlh
  have hPc := nativeQuotientHalfPlaneProjection_cover M q V hqc
  have hPf := nativeQuotientHalfPlaneProjection_fiber M q V hqt
  have hPa : let := S.toRiemannAtlas.toChartedSpace
      ∀ i z, z ∈ U i → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (P i) z :=
    nativeQuotientHalfPlaneProjection_mdifferentiableAt M q V C hV hqa
  refine ⟨S, HalfPlaneQuotientSheet P U, halfPlaneQuotientChart P U,
    halfPlaneQuotientChart_cover P U hU hP hPc,
    halfPlaneQuotientChart_analytic P U S.toRiemannSurface hPa,
    halfPlaneQuotientChart_overlap P U hPf, ?_⟩
  intro i z hz
  exact halfPlaneQuotientChart_local_inverse P U hU hP i z (hKV hz)

end LowDimensionalTopology.Geometry.Teichmuller
