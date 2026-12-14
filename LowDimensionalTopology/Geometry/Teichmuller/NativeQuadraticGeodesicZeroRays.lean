module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalPolygonSubdivision
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalZeroJoin
import all LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalZeroJoin

/-! Both actual tails of a local quadratic geodesic are rays at a zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The two tails use the supplied zero coordinate and the original clock.
No globally minimizing path or smooth reparametrization is required. -/
theorem native_quadratic_localGeodesic_zero_rays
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
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ → NativePathHasNoPause γ →
        ∀ τ : unitInterval, 0 < (τ : ℝ) → (τ : ℝ) < 1 →
        ∀ m : ℕ, 0 < m → ∀ ξ : ℂ → ℂ,
          AnalyticAt ℂ ξ (γ τ : ℂ) → ξ (γ τ : ℂ) = 0 → deriv ξ (γ τ : ℂ) ≠ 0 →
          (∀ᶠ z in 𝓝 (γ τ : ℂ),
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ (τ : ℝ) ∧ ε ≤ 1 - τ ∧
            ∃ vL vR : ℂ, ‖vL‖ = 1 ∧ ‖vR‖ = 1 ∧
              (∀ u ∈ Icc ((τ : ℝ) - ε) τ, ∃ ρ : ℝ, 0 ≤ ρ ∧
                ξ (γ.extend u : ℂ) = (ρ : ℂ) * vL) ∧
              (∀ u ∈ Icc (τ : ℝ) (τ + ε), ∃ ρ : ℝ, 0 ≤ ρ ∧
                ξ (γ.extend u : ℂ) = (ρ : ℂ) * vR) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hgeo hclock τ hτ0 hτ1 m hm ξ hξ hξ0 hξd hform
  have hzero : ψ (γ τ : ℂ) = 0 := by
    have h := hform.self_of_nhds
    rw [hξ0, zero_pow hm.ne', mul_zero, zero_mul] at h
    exact h
  let Z : Set unitInterval := {u | ψ (γ u : ℂ) = 0}
  have hZ : Z.Finite := native_quadratic_localGeodesic_zero_times_finite
    R q hq hp γ hgeo hclock
  obtain ⟨U, hU, hτU, hmin⟩ :=
    quadratic_localGeodesic_local_subpath_minimum qH.property γ hgeo τ
  let V : Set unitInterval := U ∩ (Z \ {τ})ᶜ
  have hclosed : IsClosed (Z \ {τ}) := hZ.sdiff.isClosed
  have hV : IsOpen V := hU.inter hclosed.isOpen_compl
  have hτV : τ ∈ V := ⟨hτU, fun h => h.2 rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hτV)
  let ε : ℝ := min (δ / 2) (min ((τ : ℝ) / 2) ((1 - τ) / 2))
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτ1)))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hετ : ε < (τ : ℝ) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hτ0)
  have hε1 : ε < 1 - (τ : ℝ) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.mpr hτ1))
  let l : unitInterval := ⟨(τ : ℝ) - ε, ⟨by linarith, by linarith⟩⟩
  let r : unitInterval := ⟨(τ : ℝ) + ε, ⟨by linarith, by linarith⟩⟩
  have hlτ : l < τ := by change (τ : ℝ) - ε < τ; linarith
  have hτr : τ < r := by change (τ : ℝ) < τ + ε; linarith
  have hnear (u : unitInterval) (hu : u ∈ Icc l r) : u ∈ V := by
    apply hball
    change dist (u : ℝ) (τ : ℝ) < δ
    rw [Real.dist_eq]
    have huL : (τ : ℝ) - ε ≤ u := hu.1
    have huR : (u : ℝ) ≤ τ + ε := hu.2
    apply (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hεδ
  have hlV := hnear l ⟨le_rfl, hlτ.le.trans hτr.le⟩
  have hrV := hnear r ⟨hlτ.le.trans hτr.le, le_rfl⟩
  have hτV' := hnear τ ⟨hlτ.le, hτr.le⟩
  have hfree (u : unitInterval) (hu : u ∈ Icc l r) (hne : u ≠ τ) : ψ (γ u : ℂ) ≠ 0 := by
    intro hz
    exact (hnear u hu).2 ⟨hz, hne⟩
  have hsegment (s t : unitInterval) (hsU : s ∈ U) (htU : t ∈ U) (hst : s < t)
      (hf : ∀ u ∈ Ioo s t, ψ (γ u : ℂ) ≠ 0) :
      IsQuadraticSegment upperHalfNativeSurface qH (γ.subpath s t).toContinuousMap := by
    obtain ⟨hfinite, hminimal⟩ := hmin s hsU t htU hst
    apply native_quadratic_minimum_isQuadraticSegment_of_zero_free R q hq hp
      (γ.subpath s t) hfinite hminimal (hclock.subpath s t hst)
    intro u hu0 hu1
    apply hf (Icc.convexComb s t u)
    constructor
    · change (s : ℝ) < (Icc.convexComb s t u : ℝ)
      rw [Icc.coe_convexComb]
      nlinarith [mul_pos hu0 (sub_pos.mpr (show (s : ℝ) < t from hst))]
    · change (Icc.convexComb s t u : ℝ) < (t : ℝ)
      rw [Icc.coe_convexComb]
      nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr (show (s : ℝ) < t from hst))]
  have hLseg := hsegment l τ hlV.1 hτV'.1 hlτ (fun u hu =>
    hfree u ⟨hu.1.le, hu.2.le.trans hτr.le⟩ hu.2.ne)
  have hRseg := hsegment τ r hτV'.1 hrV.1 hτr (fun u hu =>
    hfree u ⟨hlτ.le.trans hu.1.le, hu.2.le⟩ hu.1.ne')
  obtain ⟨εL, hεL, hεL1, vL, hvL, hLray⟩ :=
    native_quadratic_zero_endpoint_ray_of_segment R q hq hp (γ.subpath l τ) hLseg false
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hzero)
      m hm ξ hξ hξ0 hξd hform
  obtain ⟨εR, hεR, hεR1, vR, hvR, hRray⟩ :=
    native_quadratic_zero_endpoint_ray_of_segment R q hq hp (γ.subpath τ r) hRseg true
      (by simpa only [↓reduceIte] using hzero)
      m hm ξ hξ hξ0 hξd hform
  obtain ⟨ηL, hηL, hηLl, hL⟩ := subpath_endpoint_ray_pullback γ l τ hlτ false ξ εL hεL hεL1 vL hLray
  obtain ⟨ηR, hηR, hηRr, hR⟩ := subpath_endpoint_ray_pullback γ τ r hτr true ξ εR hεR hεR1 vR hRray
  let η := min ηL ηR
  have hη : 0 < η := lt_min hηL hηR
  have hηL' : η ≤ ηL := min_le_left _ _
  have hηR' : η ≤ ηR := min_le_right _ _
  have hηε : η ≤ ε := by
    have h := hηL'.trans hηLl
    change η ≤ (τ : ℝ) - ((τ : ℝ) - ε) at h
    linarith
  refine ⟨η, hη, hηε.trans hετ.le, hηε.trans hε1.le, vL, vR, hvL, hvR, ?_, ?_⟩
  · intro u hu
    have h := hL ((τ : ℝ) - u) ⟨by linarith [hu.2], (by linarith [hu.1] : (τ : ℝ) - u ≤ η).trans hηL'⟩
    simpa only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel] using h
  · intro u hu
    have h := hR (u - (τ : ℝ)) ⟨by linarith [hu.1], (by linarith [hu.2] : u - (τ : ℝ) ≤ η).trans hηR'⟩
    simpa only [↓reduceIte, add_sub_cancel] using h

end LowDimensionalTopology.Geometry.Teichmuller
