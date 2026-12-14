/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualQuadraticRayJoin
public import LowDimensionalTopology.Geometry.Teichmuller.ActualClockNormalizedRay
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticGeodesicNormalizedRay

/-! The actual join of two local-geodesic sides has no cusp when their
interiors are disjoint. The original paths and clocks may be different.
A common physical normalized coordinate, including order zero, determines
the two ray germs used in the genuine overlap contradiction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem actualJoin_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

/-- Genuine local-geodesic sides from any two original clocks form a
non-cuspidal join if their physical interiors do not meet. -/
theorem native_quadratic_two_actual_sides_join_no_cusp
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b d e : UpperHalfPlane} (γ : Path a b) (δ : Path d e),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ → NativePathHasNoPause γ →
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) δ → NativePathHasNoPause δ →
        ∀ cL cR : ℝ → ℂ, IsRegularQuadraticArc ψ cL → IsRegularQuadraticArc ψ cR →
        ∀ σL σR : unitInterval → unitInterval,
          Continuous σL → Continuous σR → StrictMono σL → StrictMono σR →
          (∀ u : unitInterval, cL (u : ℝ) = (γ (σL u) : ℂ)) →
          (∀ u : unitInterval, cR (u : ℝ) = (δ (σR u) : ℂ)) →
          γ (σL 1) = δ (σR 0) →
          Disjoint (cL '' Ioo (0 : ℝ) 1) (cR '' Ioo (0 : ℝ) 1) →
            derivWithin cR (Icc 0 1) 0 / derivWithin cL (Icc 0 1) 1 ∈ slitPlane := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b d e γ δ hγ hγclock hδ hδclock cL cR hcL hcR σL σR hσL hσR hmL hmR hpointL hpointR hjoin hdis
  let τL := σL 1
  let τR := σR 0
  have hLdir : (0 : ℝ) < τL :=
    (σL 0).property.1.trans_lt (show (σL 0 : ℝ) < τL from hmL zero_lt_one)
  have hRdir : (τR : ℝ) < 1 :=
    (show (τR : ℝ) < σR 1 from hmR zero_lt_one).trans_le (σR 1).property.2
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun he => hq (Subtype.ext he)
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
    intro he
    have hez := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hez
    rw [Set.indicator_of_mem hz] at hez
    exact hψz hez
  obtain ⟨m, ξ, hξ, hξ0, hξd, hnormal⟩ := s25e_natural_chart qH.property hHne (δ τR)
  rw [actualJoin_native_chartAt_fun (δ τR)] at hξ hξ0 hξd hnormal
  have hnormalψ : ∀ᶠ z in 𝓝 (δ τR : ℂ),
      ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    filter_upwards [hnormal, isOpen_upperHalf.mem_nhds (δ τR).im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _ at hz
    rwa [Set.indicator_of_mem hzH] at hz
  obtain ⟨εL, hεL, _, vL, hvL, hrL⟩ :=
    native_quadratic_localGeodesic_oneSided_normalized_ray R q hq hp γ hγ hγclock τL false
      hLdir m ξ (by simpa only [τL, hjoin] using hξ)
      (by simpa only [τL, hjoin] using hξ0) (by simpa only [τL, hjoin] using hξd)
      (by simpa only [τL, hjoin] using hnormalψ)
  obtain ⟨εR, hεR, _, vR, hvR, hrR⟩ :=
    native_quadratic_localGeodesic_oneSided_normalized_ray R q hq hp δ hδ hδclock τR true
      hRdir m ξ hξ hξ0 hξd hnormalψ
  have hLgerm : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧
      ξ (cL (1 - t)) = (ρ : ℂ) * vL :=
    terminal_actual_clock_normalized_ray γ cL σL hσL hmL.monotone hpointL ξ hεL
      (by simpa only [τL, Bool.false_eq_true, ↓reduceIte] using hrL)
  have hRgerm : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧
      ξ (cR t) = (ρ : ℂ) * vR :=
    initial_actual_clock_normalized_ray δ cR σR hσR hmR.monotone hpointR ξ hεR
      (by simpa only [τR, ↓reduceIte] using hrR)
  have hL1 : cL 1 = (γ τL : ℂ) := by simpa using hpointL 1
  have hR0 : cR 0 = (δ τR : ℂ) := by simpa using hpointR 0
  have hcjoin : cL 1 = cR 0 := hL1.trans ((congrArg UpperHalfPlane.coe hjoin).trans hR0.symm)
  apply actual_regular_join_no_cusp_of_normalized_rays cL cR hcL hcR hcjoin hdis ξ
    (by rwa [hR0]) (by rwa [hR0]) (by rwa [hR0]) vL vR hvL hvR hLgerm hRgerm

end LowDimensionalTopology.Geometry.Teichmuller
