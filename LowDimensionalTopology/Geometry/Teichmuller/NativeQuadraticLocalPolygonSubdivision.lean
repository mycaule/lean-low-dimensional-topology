/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroFreePolygonCover
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumZeroSubdivision
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLocalMinimumSubdivision

/-! Finite true-phase regular sides of the actual non-pausing local
quadratic geodesic. There is no global-minimum or bigon hypothesis.
Every side has a continuous strictly increasing clock in the original path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Finite actual minima admit regular side covers even when their traces
pass through zeros of the original differential. -/
theorem native_quadratic_minimum_polygon_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        NativePathHasNoPause L → HasFiniteActualRegularQuadraticCover ψ L 0 1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hfinite hmin hclock
  obtain ⟨n, τ, hτ0, hτ1, hτ, _, hfree⟩ :=
    native_quadratic_nonpausing_minimum_zero_subdivision R q hq hp L hfinite hmin hclock
  cases n with
  | zero =>
    have he : (0 : unitInterval) = 1 := hτ0.symm.trans hτ1
    exact (zero_ne_one he).elim
  | succ n =>
    have hside (i : Fin (n + 1)) :
        HasFiniteActualRegularQuadraticCover ψ L (τ i.castSucc) (τ i.succ) := by
      have hst := hτ (Fin.castSucc_lt_succ (i := i))
      let B := L.subpath (τ i.castSucc) (τ i.succ)
      obtain ⟨hBfinite, hBmin⟩ := quadratic_finite_minimum_subpath L hfinite hmin _ _ hst
      have hBclock : NativePathHasNoPause B := hclock.subpath _ _ hst
      have hBfree (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
          ψ (B u : ℂ) ≠ 0 := by
        apply hfree i (Icc.convexComb (τ i.castSucc) (τ i.succ) u)
        constructor
        · change (τ i.castSucc : ℝ) < (Icc.convexComb (τ i.castSucc) (τ i.succ) u : ℝ)
          rw [Icc.coe_convexComb]
          nlinarith [mul_pos hu0 (sub_pos.mpr
            (show (τ i.castSucc : ℝ) < τ i.succ from hst))]
        · change (Icc.convexComb (τ i.castSucc) (τ i.succ) u : ℝ) < (τ i.succ : ℝ)
          rw [Icc.coe_convexComb]
          nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr
            (show (τ i.castSucc : ℝ) < τ i.succ from hst))]
      have h := native_quadratic_minimum_zero_free_polygon_cover R q hq hp B
        hBfinite hBmin hBclock hBfree
      have h' := h.map_subpath hst
      simpa only [Icc.convexComb_zero, Icc.convexComb_one] using h'
    have h := hasFiniteActualRegularQuadraticCover_of_finite_covers n τ hτ hside
    rwa [hτ0, hτ1] at h

/-- Every actual non-pausing local quadratic geodesic has a finite cover
by true-phase regular sides, with its original parameter unchanged. -/
theorem native_quadratic_localGeodesic_polygon_cover
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) L → NativePathHasNoPause L →
        HasFiniteActualRegularQuadraticCover ψ L 0 1 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b L hgeo hclock
  obtain ⟨n, τ, hτ0, hτ1, hτ, hmin⟩ :=
    quadratic_localGeodesic_finite_minimum_subdivision qH.property L hgeo
  have hside (i : Fin (n + 1)) :
      HasFiniteActualRegularQuadraticCover ψ L (τ i.castSucc) (τ i.succ) := by
    have hst := hτ (Fin.castSucc_lt_succ (i := i))
    have h := native_quadratic_minimum_polygon_cover R q hq hp (L.subpath _ _)
      (hmin i).1 (hmin i).2 (hclock.subpath _ _ hst)
    simpa only [Icc.convexComb_zero, Icc.convexComb_one] using h.map_subpath hst
  have h := hasFiniteActualRegularQuadraticCover_of_finite_covers n τ hτ hside
  rwa [hτ0, hτ1] at h

/-- The full original local-geodesic trace splits into finitely many
actual smooth quadratic sides with nonzero one-sided endpoint velocities
and their exact increasing original clocks. -/
theorem native_quadratic_localGeodesic_polygon_subdivision
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) L → NativePathHasNoPause L →
        ∃ (n : ℕ) (τ : Fin (n + 2) → unitInterval),
          τ 0 = 0 ∧ τ (Fin.last (n + 1)) = 1 ∧ StrictMono τ ∧
          ∀ i : Fin (n + 1),
            HasActualRegularQuadraticArc ψ L (τ i.castSucc) (τ i.succ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hgeo hclock
  exact (native_quadratic_localGeodesic_polygon_cover R q hq hp L hgeo hclock).subdivision zero_lt_one

end LowDimensionalTopology.Geometry.Teichmuller
