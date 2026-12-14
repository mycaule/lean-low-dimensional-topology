/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticBigonExtractionProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCommonArcConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalizationRealization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLiftedFiniteMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicPolygonConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothDistance

/-! Every actual native lifted local quadratic geodesic is a minimum
among all paths with its same endpoints. No finite geometry, smoothness,
clock normalization, genus or global-minimum premise remains. The existing
finite all-path minimum and its normalization are used only as a comparison
path; the supplied original path and length are retained throughout. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

private theorem intervalFibers_of_injective {a b : UpperHalfPlane}
    (γ : Path a b) (hi : Function.Injective γ) : NativePathHasIntervalFibers γ := by
  intro s t _ he u hu
  have ht : s = t := hi he
  subst t
  exact congrArg γ (le_antisymm hu.2 hu.1)

/-- The unchanged actual native lifted local geodesic is globally minimal
among all original paths, including coinciding endpoints and arbitrary
allowed original clocks. -/
theorem native_quadratic_localGeodesic_isAllPathMinimum
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) γ →
        ∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hγ η
  by_cases hab : a = b
  · subst b
    have hconst := nativeQuadraticGeodesic_loop_constant_of_polygon_inputs R q hq
      (quadraticGeodesicFinitePolygonExtraction_proved R q hq)
      (quadraticGeodesicLocalAngleBound R q hq) hp a γ hγ
    have heq : γ = Path.refl a := by
      apply Path.ext
      funext u
      exact hconst u
    rw [heq, quadraticLengthPath_refl upperHalfNativeSurface qH a]
    exact zero_le
  · obtain ⟨δ, hδfinite, hδmin⟩ := exists_native_lifted_finite_minimum R q hq hp a b
    obtain ⟨κ, _, hκgeo, hκmin, _⟩ :=
      native_finite_minimum_smooth_normalization R q hq hp δ hab hδfinite hδmin
    have hγclock : NativePathHasNoPause γ := hγ.2.resolve_left (by
      intro hc
      exact hab (γ.source.symm.trans ((hc 1).symm.trans γ.target)))
    have hκclock : NativePathHasNoPause κ := hκgeo.2.resolve_left (by
      intro hc
      exact hab (κ.source.symm.trans ((hc 1).symm.trans κ.target)))
    have hγi := native_quadratic_nonpausing_localGeodesic_injective R q hq hp γ hγ.1 hγclock
    have hκi := native_quadratic_nonpausing_localGeodesic_injective R q hq hp κ hκgeo.1 hκclock
    have hγfinite := quadratic_localGeodesic_length_lt_top qH.property γ hγ.1
    have hκfinite := quadratic_localGeodesic_length_lt_top qH.property κ hκgeo.1
    have htrace := native_quadratic_geodesic_range_eq_proved R q hq hp γ κ hab hγ hκgeo
    have hlength := native_finite_sameTrace_length_eq R q hp γ κ hab hγfinite hκfinite
      (intervalFibers_of_injective γ hγi) (intervalFibers_of_injective κ hκi) htrace
    rw [hlength]
    exact hκmin η

/-- The exact local-to-global length comparison when the original
non-pausing clock is supplied separately. -/
theorem native_quadratic_nonpausing_localGeodesic_isAllPathMinimum
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ → NativePathHasNoPause γ →
        ∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hgeo hclock
  exact native_quadratic_localGeodesic_isAllPathMinimum R q hq hp γ ⟨hgeo, Or.inr hclock⟩

/-- The supplied original local geodesic realizes the exact native
all-path distance, with the original extended-valued length unchanged. -/
theorem native_quadratic_localGeodesic_length_eq_distance
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) γ →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ =
          phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) a b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hγ
  exact le_antisymm (le_iInf (native_quadratic_localGeodesic_isAllPathMinimum R q hq hp γ hγ))
    (iInf_le _ γ)

end LowDimensionalTopology.Geometry.Teichmuller
