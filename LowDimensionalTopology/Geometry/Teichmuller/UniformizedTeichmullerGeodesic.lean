module

public import LowDimensionalTopology.Geometry.Teichmuller.UniformizedTeichmullerLocalForm
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerConeInterval
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticGeodesicNormalizedRays
public import LowDimensionalTopology.Geometry.Teichmuller.LiftedQuadraticNaturalDistance
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic
import all LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSegmentLocalGeodesic

/-! Actual Teichmüller lifts preserve local quadratic geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology UpperHalfPlane ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The same non-pausing local geodesic, mapped by the actual lifted
Teichmüller homeomorphism, is a local geodesic of the terminal differential. -/
theorem isPhiGeodesicRS_uniformizedTeichmuller_map
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (r : HolomorphicQuadraticDifferential S.toRiemannAtlas) (hq : q ≠ 0) (hr : r ≠ 0)
    {f : X ≃ₜ Y} {k : ℝ}
    (hf : let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      IsTeichmullerMap f (q : X → ℂ → ℂ) (r : Y → ℂ → ℂ) k)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    {Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p' : ℍ → Y} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := S.toRiemannAtlas.toChartedSpace
    letI := S.toRiemannAtlas.isManifold
    ∀ (hp : IsUniformization Γ p) (hp' : IsUniformization Δ p')
      (F : ℍ ≃ₜ ℍ) (_hF : ∀ z, p' (F z) = f (p z)),
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      let rH := upperHalfNativeQuadratic (utm_liftQD (r : Y → ℂ → ℂ) p')
        (utm_liftQD_differentiableOn r.property hp')
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : ℍ} (γ : Path a b),
        IsPhiGeodesicRS (qH : ℍ → ℂ → ℂ) γ → NativePathHasNoPause γ →
          IsPhiGeodesicRS (rH : ℍ → ℂ → ℂ) (γ.map F.continuous) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := S.t2Space
  let := S.connectedSpace
  intro hp hp' F hF
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let rH := upperHalfNativeQuadratic (utm_liftQD (r : Y → ℂ → ℂ) p')
    (utm_liftQD_differentiableOn r.property hp')
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  let := upperHalfNativeSurface.t2Space
  let := upperHalfNativeSurface.connectedSpace
  dsimp only
  intro a b γ hgeo hclock
  let δ := γ.map F.continuous
  have hfinite := quadratic_localGeodesic_length_lt_top qH.property γ hgeo
  obtain ⟨K, hK⟩ := nativeH_lipschitz_of_length_lt_top (qH : ℍ → ℂ → ℂ) γ hfinite
  have hqH := native_lifted_coefficient_ne_zero R q hq hp
  intro t₀ ht₀
  let τ : unitInterval := ⟨t₀, ht₀⟩
  let z₀ := γ τ
  let z₁ := F z₀
  have hγ0 : γ.extend t₀ = z₀ := γ.extend_apply ht₀
  have hδ0 : δ.extend t₀ = z₁ := congrArg F hγ0
  obtain ⟨m, ξ, η, hξ, hη, hstretch⟩ :=
    uniformizedTeichmuller_local_normal_form hf hp hp' F hF z₀
  obtain ⟨ρ, W, hρ, hW, hρH, hξa, hξi, _⟩ :=
    native_quadratic_model_neighborhood R q hq hp z₀ m ξ hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2
  obtain ⟨σ, V, hσ, hV, hσH, hηa, hηi, hlower⟩ :=
    native_quadratic_model_neighborhood S r hr hp' z₁ m η hη.1 hη.2.1 hη.2.2.1 hη.2.2.2
  obtain ⟨U, hU, hdist⟩ := exists_lifted_phiDistRS_eq_naturalCoordinate
    R q hq hp z₀ m ξ hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2
  obtain ⟨εray, hεray, vL, vR, hvL, hvR, hrL, hrR⟩ :=
    native_quadratic_localGeodesic_normalized_rays R q hq hp γ hgeo hclock τ m ξ
      hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2
  obtain ⟨εgeo, hεgeo, hshort⟩ := hgeo t₀ ht₀
  obtain ⟨J, hJ, hτJ, hγinj⟩ :=
    quadratic_localGeodesic_isLocallyInjective qH.property hqH γ hgeo hclock τ
  obtain ⟨εinj, hεinj, hJball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hτJ)
  let hηstrict := hη.1.hasStrictDerivAt
  let invη := hηstrict.localInverse η (deriv η (z₁ : ℂ)) (z₁ : ℂ) hη.2.2.1
  obtain ⟨Kinv, Iinv, hIinv, hInvLip⟩ :=
    (hηstrict.to_localInverse hη.2.2.1).hasStrictFDerivAt.exists_lipschitzOnWith
  have hInv : ∀ᶠ z in 𝓝 (z₁ : ℂ), invη (η z) = z :=
    hηstrict.eventually_left_inverse hη.2.2.1
  have hγc : Continuous (fun u : ℝ => (γ.extend u : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp γ.continuous_extend
  have hδc : Continuous (fun u : ℝ => (δ.extend u : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp δ.continuous_extend
  have hγlim : Tendsto (fun u : ℝ => (γ.extend u : ℂ)) (𝓝 t₀) (𝓝 (z₀ : ℂ)) := by
    have h : Tendsto (fun u : ℝ => (γ.extend u : ℂ)) (𝓝 t₀) (𝓝 (γ.extend t₀ : ℂ)) :=
      hγc.continuousAt
    rwa [hγ0] at h
  have hδlim : Tendsto (fun u : ℝ => (δ.extend u : ℂ)) (𝓝 t₀) (𝓝 (z₁ : ℂ)) := by
    have h : Tendsto (fun u : ℝ => (δ.extend u : ℂ)) (𝓝 t₀) (𝓝 (δ.extend t₀ : ℂ)) :=
      hδc.continuousAt
    rwa [hδ0] at h
  have hform : ∀ᶠ u in 𝓝 t₀,
      η (δ.extend u : ℂ) = teichStretchZero k m (ξ (γ.extend u : ℂ)) := by
    filter_upwards [hγlim.eventually hstretch] with u hu
    change η (F (γ.extend u) : ℂ) = _
    simpa only [UpperHalfPlane.ofComplex_apply] using hu
  have hrealγlim : Tendsto γ.extend (𝓝 t₀) (𝓝 z₀) := by
    have h : Tendsto γ.extend (𝓝 t₀) (𝓝 (γ.extend t₀)) := γ.continuous_extend.continuousAt
    rwa [hγ0] at h
  have hrealδlim : Tendsto δ.extend (𝓝 t₀) (𝓝 z₁) := by
    have h : Tendsto δ.extend (𝓝 t₀) (𝓝 (δ.extend t₀)) := δ.continuous_extend.continuousAt
    rwa [hδ0] at h
  have hN : ∀ᶠ u in 𝓝 t₀,
      γ.extend u ∈ W ∧ γ.extend u ∈ U ∧ (γ.extend u : ℂ) ∈ ball (z₀ : ℂ) ρ ∧
      δ.extend u ∈ V ∧ (δ.extend u : ℂ) ∈ ball (z₁ : ℂ) σ ∧
      η (δ.extend u : ℂ) = teichStretchZero k m (ξ (γ.extend u : ℂ)) ∧
      invη (η (δ.extend u : ℂ)) = (δ.extend u : ℂ) ∧ η (δ.extend u : ℂ) ∈ Iinv := by
    filter_upwards [hrealγlim.eventually hW, hrealγlim.eventually hU,
      hγlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ)),
      hrealδlim.eventually hV, hδlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hσ)),
      hform, hδlim.eventually hInv,
      (hη.1.continuousAt.tendsto.comp hδlim).eventually hIinv]
      with u h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  obtain ⟨ε₀, hε₀, hnear⟩ := Metric.mem_nhds_iff.mp hN
  let e : ℝ := min ε₀ (min εray (min εgeo εinj))
  have he : 0 < e := lt_min hε₀ (lt_min hεray (lt_min hεgeo hεinj))
  have he₀ : e ≤ ε₀ := min_le_left _ _
  have heRay : e ≤ εray := (min_le_right _ _).trans (min_le_left _ _)
  have heGeo : e ≤ εgeo := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have heInj : e ≤ εinj := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨e / 2, half_pos he, ?_⟩
  intro s hs t ht hleft hst hright
  have hclose (u : ℝ) (hu : u ∈ Icc s t) : |u - t₀| < e / 2 := by
    apply abs_lt.mpr
    constructor <;> linarith [hu.1, hu.2]
  have h01 (u : ℝ) (hu : u ∈ Icc s t) : u ∈ Icc (0 : ℝ) 1 :=
    ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hdata (u : ℝ) (hu : u ∈ Icc s t) :
      γ.extend u ∈ W ∧ γ.extend u ∈ U ∧ (γ.extend u : ℂ) ∈ ball (z₀ : ℂ) ρ ∧
      δ.extend u ∈ V ∧ (δ.extend u : ℂ) ∈ ball (z₁ : ℂ) σ ∧
      η (δ.extend u : ℂ) = teichStretchZero k m (ξ (γ.extend u : ℂ)) ∧
      invη (η (δ.extend u : ℂ)) = (δ.extend u : ℂ) ∧ η (δ.extend u : ℂ) ∈ Iinv := by
    apply hnear
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hclose u hu).trans ((half_lt_self he).trans_le he₀)
  have hJmem (u : ℝ) (hu : u ∈ Icc s t) : (⟨u, h01 u hu⟩ : unitInterval) ∈ J := by
    apply hJball
    change dist u t₀ < εinj
    rw [Real.dist_eq]
    exact (hclose u hu).trans ((half_lt_self he).trans_le heInj)
  have hKst := hK.mono (Icc_subset_Icc hs.1 ht.2)
  obtain ⟨Kξ, hKξ⟩ := s25e_comp_lipschitz isOpen_ball
    (fun z hz => (hξa z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt)
    hKst (fun u hu => (hdata u hu).2.2.1)
  have hξinj : InjOn (fun u : ℝ => ξ (γ.extend u : ℂ)) (Icc s t) := by
    intro u hu v hv huv
    have hγuv := UpperHalfPlane.coe_injective
      (hξi (ball_subset_closedBall (hdata u hu).2.2.1)
        (ball_subset_closedBall (hdata v hv).2.2.1) huv)
    have heq : γ ⟨u, h01 u hu⟩ = γ ⟨v, h01 v hv⟩ := by
      simpa only [γ.extend_apply (h01 u hu), γ.extend_apply (h01 v hv)] using hγuv
    exact congrArg (fun x : unitInterval => (x : ℝ)) (hγinj (hJmem u hu) (hJmem v hv) heq)
  have hsourceLen := native_quadratic_lengthOn_eq_model_integral R q hp z₀ m ξ ρ hρ hρH hξa hξi
    γ s t hs.1 hst ht.2 ⟨K, hKst⟩ (fun u hu => (hdata u hu).2.2.1)
  have hsourceMin : (∫⁻ u in Ioo s t,
      phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (ξ (γ.extend u : ℂ)) *
        ‖deriv (fun v => ξ (γ.extend v : ℂ)) u‖ₑ) =
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
        (ξ (γ.extend s : ℂ)) (ξ (γ.extend t : ℂ)) := by
    rw [← hsourceLen]
    rw [hshort s hs t ht (by linarith) hst (by linarith)]
    exact hdist _ (hdata s (left_mem_Icc.mpr hst.le)).2.1 _ (hdata t (right_mem_Icc.mpr hst.le)).2.1
  obtain ⟨C, hC, hmodel⟩ := teichStretchZero_interval_shortest_of_radial_tails
    hf.k_nonneg hf.k_lt_one m hst hKξ hξinj (by rw [hγ0]; exact hξ.2.1)
    vL vR hvL hvR
    (fun u hu huτ => hrL u (h01 u hu) (by
      have hc := (abs_le.mp (hclose u hu).le).1
      dsimp only [τ]
      linarith) huτ)
    (fun u hu hτu => hrR u (h01 u hu) hτu (by
      have hc := (abs_le.mp (hclose u hu).le).2
      dsimp only [τ]
      linarith)) hsourceMin
  have hηLip : LipschitzOnWith C (fun u => η (δ.extend u : ℂ)) (Icc s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [(hdata u hu).2.2.2.2.2.1, (hdata v hv).2.2.2.2.2.1]
    exact hC.dist_le_mul u hu v hv
  have hδLip : LipschitzOnWith (Kinv * C) (fun u => (δ.extend u : ℂ)) (Icc s t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [← (hdata u hu).2.2.2.2.2.2.1, ← (hdata v hv).2.2.2.2.2.2.1]
    calc
      dist _ _ ≤ Kinv * dist (η (δ.extend u : ℂ)) (η (δ.extend v : ℂ)) :=
        hInvLip.dist_le_mul _ (hdata u hu).2.2.2.2.2.2.2 _ (hdata v hv).2.2.2.2.2.2.2
      _ ≤ Kinv * (C * dist u v) := mul_le_mul_of_nonneg_left (hηLip.dist_le_mul u hu v hv) Kinv.property
      _ = (Kinv * C : NNReal) * dist u v := by rw [NNReal.coe_mul]; ring
  apply le_antisymm
  · rw [native_quadratic_lengthOn_eq_model_integral S r hp' z₁ m η σ hσ hσH hηa hηi
      δ s t hs.1 hst ht.2 ⟨Kinv * C, hδLip⟩ (fun u hu => (hdata u hu).2.2.2.2.1)]
    have heq : (∫⁻ u in Ioo s t,
        phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m) (η (δ.extend u : ℂ)) *
          ‖deriv (fun v => η (δ.extend v : ℂ)) u‖ₑ) =
        ∫⁻ u in Ioo s t,
          phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m)
            (teichStretchZero k m (ξ (γ.extend u : ℂ))) *
            ‖deriv (fun v => teichStretchZero k m (ξ (γ.extend v : ℂ))) u‖ₑ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      have hev : (fun v => η (δ.extend v : ℂ)) =ᶠ[𝓝 u]
          (fun v => teichStretchZero k m (ξ (γ.extend v : ℂ))) := by
        filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
        exact (hdata v hv).2.2.2.2.2.1
      rw [hev.deriv_eq, (hdata u (Ioo_subset_Icc_self hu)).2.2.2.2.2.1]
    rw [heq]
    refine hmodel.trans ?_
    rw [← (hdata s (left_mem_Icc.mpr hst.le)).2.2.2.2.2.1,
      ← (hdata t (right_mem_Icc.mpr hst.le)).2.2.2.2.2.1]
    exact le_iInf fun β => hlower _ (hdata s (left_mem_Icc.mpr hst.le)).2.2.2.1
      _ (hdata t (right_mem_Icc.mpr hst.le)).2.2.2.1 β
  · obtain ⟨β, _, hβ⟩ := s25i_subpath_length (q := (rH : ℍ → ℂ → ℂ)) δ hs.1 hst ht.2
    exact (iInf_le _ β).trans hβ

end LowDimensionalTopology.Geometry.Teichmuller
