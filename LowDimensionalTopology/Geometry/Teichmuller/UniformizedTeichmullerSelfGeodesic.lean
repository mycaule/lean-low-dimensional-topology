module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLengthHomogeneity

/-! Local quadratic geodesics under normalized self maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Lifted coefficients commute with scalar multiplication in the actual atlas. -/
theorem utm_liftQD_smul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (q : X → ℂ → ℂ) (p : ℍ → X) (c : ℂ) :
    utm_liftQD (c • q) p = c • utm_liftQD q p := by
  funext z
  simp only [utm_liftQD, Pi.smul_apply, smul_eq_mul]
  exact mul_assoc _ _ _

theorem upperHalfNativeQuadratic_smul (ψ : ℂ → ℂ)
    (hψ : DifferentiableOn ℂ ψ upperHalf) (c : ℂ)
    (hcψ : DifferentiableOn ℂ (c • ψ) upperHalf) :
    (upperHalfNativeQuadratic (c • ψ) hcψ : ℍ → ℂ → ℂ) =
      c • (upperHalfNativeQuadratic ψ hψ : ℍ → ℂ → ℂ) := by
  funext x z
  change upperHalf.indicator (c • ψ) z = c * upperHalf.indicator ψ z
  by_cases hz : z ∈ upperHalf <;> simp [hz]

theorem NativePathHasNoPause.map_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X} {γ : Path a b} (hγ : NativePathHasNoPause γ) (f : X ≃ₜ Y) :
    NativePathHasNoPause (γ.map f.continuous) := by
  intro s t hst
  obtain ⟨u, hu, hne⟩ := hγ s t hst
  exact ⟨u, hu, fun he => hne (f.injective he)⟩

/-- If the terminal differential is a nonzero scalar multiple of the initial
one, the actual lift preserves local geodesics of that same differential. -/
theorem isPhiGeodesicRS_uniformizedTeichmuller_self_map
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {f : X ≃ₜ X} {k : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ) (c • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z))
        {a b : ℍ} (γ : Path a b),
        IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) γ → NativePathHasNoPause γ →
          IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.map F.continuous) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let r : HolomorphicQuadraticDifferential R.toRiemannAtlas := c • q
  have hr : r ≠ 0 := smul_ne_zero hc hq
  let rH := upperHalfNativeQuadratic (utm_liftQD (r : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn r.property hp)
  have hscale : (rH : ℍ → ℂ → ℂ) = c • (qH : ℍ → ℂ → ℂ) := by
    funext x z
    change upperHalf.indicator (utm_liftQD (c • (q : X → ℂ → ℂ)) p) z =
      c * upperHalf.indicator (utm_liftQD (q : X → ℂ → ℂ) p) z
    rw [utm_liftQD_smul]
    by_cases hz : z ∈ upperHalf <;> simp [hz]
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro F hF a b γ hgeo hclock
  have hmap := isPhiGeodesicRS_uniformizedTeichmuller_map R R q r hq hr hf hp hp F hF
    γ hgeo hclock
  change IsPhiGeodesicRS (rH : ℍ → ℂ → ℂ) (γ.map F.continuous) at hmap
  rw [hscale] at hmap
  exact (isPhiGeodesicRS_smul_iff _ c hc).mp hmap

end LowDimensionalTopology.Geometry.Teichmuller
