module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticGeodesicZeroRays
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticNormalizedEndpointRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalZeroJoin
import all LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalZeroJoin

/-! A one-sided normalized ray at any actual time, including a regular
endpoint of order zero. This follows the actual-clock construction in
`NativeQuadraticGeodesicOneSidedRay`, with the normalized endpoint ray
proved also at order zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The supplied zero coordinate sends the actual chosen tail to one ray.
The direction flag selects the right tail or the left tail of the same clock. -/
theorem native_quadratic_localGeodesic_oneSided_normalized_ray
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
        ∀ (τ : unitInterval) (first : Bool),
        (if first then (τ : ℝ) < 1 else 0 < (τ : ℝ)) →
        ∀ (m : ℕ) (ξ : ℂ → ℂ),
          AnalyticAt ℂ ξ (γ τ : ℂ) → ξ (γ τ : ℂ) = 0 → deriv ξ (γ τ : ℂ) ≠ 0 →
          (∀ᶠ z in 𝓝 (γ τ : ℂ),
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ (if first then 1 - (τ : ℝ) else (τ : ℝ)) ∧
            ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ u ∈ Icc (0 : ℝ) ε, ∃ ρ : ℝ, 0 ≤ ρ ∧
              ξ (γ.extend (if first then (τ : ℝ) + u else (τ : ℝ) - u) : ℂ) =
                (ρ : ℂ) * v := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b γ hgeo hclock τ first hdir m ξ hξ hξ0 hξd hform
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
  let d : ℝ := if first then 1 - (τ : ℝ) else (τ : ℝ)
  have hd : 0 < d := by cases first <;> simp only [d, Bool.false_eq_true, ↓reduceIte] at * <;> linarith
  let ε : ℝ := min (δ / 2) (d / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hd)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hεd : ε < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  let v : unitInterval := ⟨if first then (τ : ℝ) + ε else (τ : ℝ) - ε, by
    cases first <;> simp only [Bool.false_eq_true, ↓reduceIte, d] at *
    · exact ⟨by linarith, by linarith [τ.property.2]⟩
    · exact ⟨by linarith [τ.property.1], by linarith⟩⟩
  let s : unitInterval := if first then τ else v
  let t : unitInterval := if first then v else τ
  have hst : s < t := by
    cases first <;> dsimp only [s, t, v] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> change (_ : ℝ) < _ <;> linarith
  have hnear (u : unitInterval) (hu : u ∈ Icc s t) : u ∈ V := by
    apply hball
    change dist (u : ℝ) (τ : ℝ) < δ
    rw [Real.dist_eq]
    have habs : |(u : ℝ) - τ| ≤ ε := by
      cases first <;> simp only [s, t, v, Bool.false_eq_true, ↓reduceIte] at hu
      · have hL : (τ : ℝ) - ε ≤ u := hu.1
        have hR : (u : ℝ) ≤ τ := hu.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hL : (τ : ℝ) ≤ u := hu.1
        have hR : (u : ℝ) ≤ τ + ε := hu.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans_lt hεδ
  have hsV := hnear s ⟨le_rfl, hst.le⟩
  have htV := hnear t ⟨hst.le, le_rfl⟩
  obtain ⟨hfinite, hminimal⟩ := hmin s hsV.1 t htV.1 hst
  have hfree (u : unitInterval) (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
      ψ ((γ.subpath s t) u : ℂ) ≠ 0 := by
    let w := Icc.convexComb s t u
    have hsw : s < w := by
      change (s : ℝ) < (Icc.convexComb s t u : ℝ)
      rw [Icc.coe_convexComb]
      nlinarith [mul_pos hu0 (sub_pos.mpr (show (s : ℝ) < t from hst))]
    have hwt : w < t := by
      change (Icc.convexComb s t u : ℝ) < (t : ℝ)
      rw [Icc.coe_convexComb]
      nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr (show (s : ℝ) < t from hst))]
    intro hz
    have hwτ : w ≠ τ := by
      cases first
      · exact hwt.ne
      · exact hsw.ne'
    exact (hnear w ⟨hsw.le, hwt.le⟩).2 ⟨hz, hwτ⟩
  have hseg := native_quadratic_minimum_isQuadraticSegment_of_zero_free R q hq hp
    (γ.subpath s t) hfinite hminimal (hclock.subpath s t hst) hfree
  obtain ⟨ε₀, hε₀, hε₀1, w, hw, hray⟩ :=
    native_quadratic_normalized_endpoint_ray_of_segment R q hq hp (γ.subpath s t) hseg first
      m ξ
      (by cases first <;> simpa only [s, t, Bool.false_eq_true, ↓reduceIte] using hξ)
      (by cases first <;> simpa only [s, t, Bool.false_eq_true, ↓reduceIte] using hξ0)
      (by cases first <;> simpa only [s, t, Bool.false_eq_true, ↓reduceIte] using hξd)
      (by cases first <;> simpa only [s, t, Bool.false_eq_true, ↓reduceIte] using hform)
  obtain ⟨η, hη, hηst, hηray⟩ :=
    subpath_endpoint_ray_pullback γ s t hst first ξ ε₀ hε₀ hε₀1 w hray
  have hηε : η ≤ ε := by
    have hdiff : (t : ℝ) - s = ε := by
      cases first <;> simp only [s, t, v, Bool.false_eq_true, ↓reduceIte] <;> ring
    rwa [hdiff] at hηst
  refine ⟨η, hη, hηε.trans hεd.le, w, hw, ?_⟩
  intro u hu
  have h := hηray u hu
  cases first <;> simpa only [s, t, Bool.false_eq_true, ↓reduceIte] using h

end LowDimensionalTopology.Geometry.Teichmuller
