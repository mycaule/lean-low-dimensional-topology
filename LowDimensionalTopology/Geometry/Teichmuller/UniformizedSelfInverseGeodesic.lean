module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerSelfGeodesic

/-! Both directions of an actual normalized self map preserve quadratic local geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The inverse lift preserves local geodesics of the same original differential. -/
theorem isPhiGeodesicRS_uniformizedTeichmuller_self_inverse
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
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
          IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.map F.symm.continuous) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  intro hp
  let K : ℝ := (1 + k) / (1 - k)
  have hK : 0 < K := div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  let r : HolomorphicQuadraticDifferential R.toRiemannAtlas := (-(K : ℂ)) • q
  have hr : r ≠ 0 := smul_ne_zero (neg_ne_zero.mpr hKc) hq
  have hinitial : -((K : ℂ) • (q : X → ℂ → ℂ)) = (r : X → ℂ → ℂ) := by
    funext x z
    simp only [r, Submodule.coe_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  have hterminal : ((-(K ^ 2) : ℝ) : ℂ) • (q : X → ℂ → ℂ) =
      (K : ℂ) • (r : X → ℂ → ℂ) := by
    funext x z
    simp only [r, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hi := utm_x_teichmullerMap_symm hf
  change IsTeichmullerMap f.symm (-((K : ℂ) • (q : X → ℂ → ℂ)))
    (((-(K ^ 2) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k at hi
  rw [hinitial, hterminal] at hi
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let rH := upperHalfNativeQuadratic (utm_liftQD (r : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn r.property hp)
  have hscale : (rH : ℍ → ℂ → ℂ) = (-(K : ℂ)) • (qH : ℍ → ℂ → ℂ) := by
    funext x z
    change upperHalf.indicator (utm_liftQD ((-(K : ℂ)) • (q : X → ℂ → ℂ)) p) z =
      -(K : ℂ) * upperHalf.indicator (utm_liftQD (q : X → ℂ → ℂ) p) z
    rw [utm_liftQD_smul]
    by_cases hz : z ∈ upperHalf <;> simp [hz]
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro F hF a b γ hgeo hclock
  have hFlift (z : ℍ) : p (F.symm z) = f.symm (p z) := by
    apply f.injective
    rw [f.apply_symm_apply, ← hF, F.apply_symm_apply]
  have hgeo' : IsPhiGeodesicRS (rH : ℍ → ℂ → ℂ) γ := by
    rw [hscale]
    exact isPhiGeodesicRS_smul _ _ (neg_ne_zero.mpr hKc) hgeo
  have hmap := isPhiGeodesicRS_uniformizedTeichmuller_self_map R r hr hKc hi
    hp F.symm hFlift γ hgeo' hclock
  change IsPhiGeodesicRS (rH : ℍ → ℂ → ℂ) (γ.map F.symm.continuous) at hmap
  rw [hscale] at hmap
  exact (isPhiGeodesicRS_smul_iff _ _ (neg_ne_zero.mpr hKc)).mp hmap

/-- All positive and negative powers of the same actual lift preserve
local geodesics of the original differential and their clocks. -/
theorem isPhiGeodesicRS_uniformizedTeichmuller_self_zpow
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {f : X ≃ₜ X} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ)
        ((((1 + k) / (1 - k) : ℝ) : ℂ) • (q : X → ℂ → ℂ)) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p (F z) = f (p z)) (j : ℤ)
        {a b : ℍ} (γ : Path a b),
        IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) γ → NativePathHasNoPause γ →
          IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.map (F ^ j).continuous) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro F hF j
  let P (G : ℍ ≃ₜ ℍ) : Prop := ∀ (a b : ℍ) (γ : Path a b),
    IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) γ → NativePathHasNoPause γ →
      IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) (γ.map G.continuous)
  have hK : 0 < (1 + k) / (1 - k) :=
    div_pos (by linarith [hf.k_nonneg]) (by linarith [hf.k_lt_one])
  have hKc : (((1 + k) / (1 - k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  change P (F ^ j)
  refine zpow_induction_left (P := P) ?_ ?_ ?_ j
  · intro a b γ hgeo _
    have he : γ.map (1 : ℍ ≃ₜ ℍ).continuous = γ := by ext u; rfl
    rwa [he]
  · intro G hG a b γ hgeo hclock
    change IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ)
      ((γ.map G.continuous).map F.continuous)
    exact isPhiGeodesicRS_uniformizedTeichmuller_self_map R q hq hKc hf hp F hF
      (γ.map G.continuous) (hG a b γ hgeo hclock) (hclock.map_homeomorph G)
  · intro G hG a b γ hgeo hclock
    change IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ)
      ((γ.map G.continuous).map F.symm.continuous)
    exact isPhiGeodesicRS_uniformizedTeichmuller_self_inverse R q hq hf hp F hF
      (γ.map G.continuous) (hG a b γ hgeo hclock) (hclock.map_homeomorph G)

end LowDimensionalTopology.Geometry.Teichmuller
