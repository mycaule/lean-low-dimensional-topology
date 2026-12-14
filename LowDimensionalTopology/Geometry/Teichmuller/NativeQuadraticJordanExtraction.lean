/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalFiniteness
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.TwoPathJordanExtraction

/-! Topological Jordan extraction for native lifted paths.
The zero-time finiteness and local injectivity are proved before
this extraction; no polygon, angle estimate, or global uniqueness is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Topology Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces LiZhongQC Auxiliary.Topology

/-- The actual lifted local geodesic is locally embedded in its original
clock whenever that clock has no pauses. -/
theorem native_quadratic_localGeodesic_isLocallyInjective
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ →
        NativePathHasNoPause γ → IsLocallyInjective γ := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hgeo hclock
  have hqfun : (q : X → ℂ → ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqfun hp
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    intro he
    have hzero := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hzero
    rw [Set.indicator_of_mem hz] at hzero
    exact hψz hzero
  exact quadratic_localGeodesic_isLocallyInjective qH.property hHne γ hgeo hclock

private theorem nativeClock_noPause_of_endpoints_ne
    {Y : Type} [TopologicalSpace Y] {a b : Y} (γ : Path a b)
    (hclock : NativeQuadraticPathClock γ) (hab : a ≠ b) : NativePathHasNoPause γ := by
  rcases hclock with hc | hn
  · exact (hab (γ.source.symm.trans ((hc 1).symm.trans γ.target))).elim
  · exact hn

/-- Distinct original lifted local-geodesic traces yield actual Jordan
subloop or bigon data, without changing either original path or its quantifiers. -/
theorem native_quadratic_geodesic_actual_jordan_extraction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) α →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) β →
        range α ≠ range β →
        HasActualSimpleSubloop α ∨ HasActualSimpleSubloop β ∨
          HasActualTwoPathBigon α β ∨ HasActualTwoPathBigon β α := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hab hα hβ hne
  have hαn := nativeClock_noPause_of_endpoints_ne α hα.2 hab
  have hβn := nativeClock_noPause_of_endpoints_ne β hβ.2 hab
  exact actual_twoPath_jordan_extraction α β
    (native_quadratic_localGeodesic_isLocallyInjective R q hq hp α hα.1 hαn)
    (native_quadratic_localGeodesic_isLocallyInjective R q hq hp β hβ.1 hβn) hne

/-- A repeated nonconstant actual lifted local geodesic contains a genuine
Jordan subloop within the very same supplied real parameter interval. -/
theorem native_quadratic_geodesic_actual_subinterval_jordan
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ →
        ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → δ.extend s = δ.extend t →
        (∃ u ∈ Icc s t, δ.extend u ≠ δ.extend s) →
        ∃ u v : unitInterval,
          s ≤ (u : ℝ) ∧ u < v ∧ (v : ℝ) ≤ t ∧ δ u = δ v ∧
          InjOn δ (Ico u v) ∧ TauCeti.IsJordanCurve (δ '' Icc u v) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b δ hδ s t hs hst ht hclose hnon
  let si : unitInterval := ⟨s, hs, hst.le.trans ht⟩
  let ti : unitInterval := ⟨t, hs.trans hst.le, ht⟩
  have hclock : NativePathHasNoPause δ := by
    rcases hδ.2 with hc | hn
    · obtain ⟨u, hu, hne⟩ := hnon
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hu.1, hu.2.trans ht⟩
      rw [δ.extend_apply huI, δ.extend_apply si.property] at hne
      exact (hne ((hc ⟨u, huI⟩).trans (hc si).symm)).elim
    · exact hn
  have hloc := native_quadratic_localGeodesic_isLocallyInjective
    R q hq hp δ hδ.1 hclock
  have hcloseI : δ si = δ ti := by
    change δ.extend (si : ℝ) = δ.extend (ti : ℝ) at hclose
    rwa [δ.extend_apply si.property, δ.extend_apply ti.property] at hclose
  obtain ⟨u, v, hsu, huv, hvt, heq, hinj⟩ :=
    exists_simple_subinterval_loop_within_of_locallyInjective
      δ.continuous hloc si ti hst hcloseI
  exact ⟨u, v, hsu, huv, hvt, heq, hinj,
    actual_simple_subinterval_loop_isJordanCurve δ u v huv heq hinj⟩

end LowDimensionalTopology.Geometry.Teichmuller
