module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLipschitzNormalization

/-!
# The original native quadratic geodesic in its planar coordinate

The native infimum and the planar infimum use the same Lipschitz paths and
the same weighted integral. Their equality exposes the existing planar
natural-coordinate straightening theorem to the actual normalized minimum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem native_path_of_planar_curve
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (β : LRCurve),
        IsPathIn upperHalf (a : ℂ) (b : ℂ) β →
        ∃ δ : Path a b,
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ = phiLength ψ β := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b β hβ
  obtain ⟨⟨K, hK⟩, h0, h1, htrace⟩ := hβ
  have hIm (u : unitInterval) : 0 < (β.toFun (u : ℝ)).im :=
    htrace ⟨(u : ℝ), u.property, rfl⟩
  have hc : Continuous (fun u : unitInterval => β.toFun (u : ℝ)) :=
    hK.continuousOn.comp_continuous continuous_subtype_val (fun u => u.property)
  let δ : Path a b :=
    ⟨⟨fun u => ⟨β.toFun (u : ℝ), hIm u⟩, hc.upperHalfPlaneMk hIm⟩,
      by apply UpperHalfPlane.coe_injective; exact h0,
      by apply UpperHalfPlane.coe_injective; exact h1⟩
  have heq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (δ.extend u : ℂ) = β.toFun u := by
    rw [δ.extend_apply hu]
    rfl
  have hδLip : LipschitzOnWith K (fun u : ℝ => (δ.extend u : ℂ)) (Icc 0 1) := by
    intro u hu v hv
    change edist (δ.extend u : ℂ) (δ.extend v : ℂ) ≤ (K : ENNReal) * edist u v
    rw [heq u hu, heq v hv]
    exact hK hu hv
  refine ⟨δ, ?_⟩
  have hlen := liftedQuadraticLengthOn_eq_integral_of_lipschitz R q hp a b δ 0 1
    le_rfl zero_lt_one le_rfl ⟨K, hδLip⟩
  change phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ 0 1 = _
  rw [hlen]
  change (∫⁻ u in Ioo (0 : ℝ) 1,
    phiDensity ψ (δ.extend u : ℂ) * ‖deriv (fun v : ℝ => (δ.extend v : ℂ)) u‖ₑ) =
    ∫⁻ u in Ioo (0 : ℝ) 1, phiDensity ψ (β.toFun u) * ‖deriv β.toFun u‖ₑ
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have he : (fun v : ℝ => (δ.extend v : ℂ)) =ᶠ[𝓝 u] β.toFun := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact heq v (Ioo_subset_Icc_self hv)
  change phiDensity ψ (δ.extend u : ℂ) *
      ‖deriv (fun v : ℝ => (δ.extend v : ℂ)) u‖ₑ =
    phiDensity ψ (β.toFun u) * ‖deriv β.toFun u‖ₑ
  rw [he.deriv_eq, heq u (Ioo_subset_Icc_self hu)]

/-- The original lifted native distance equals the planar weighted-distance
infimum, without changing its coefficient or admissible path lengths. -/
theorem native_lifted_distance_eq_planar_distance
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ a b : UpperHalfPlane,
        phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) a b =
          metricDist upperHalf (phiDensity ψ) (a : ℂ) (b : ℂ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b
  apply le_antisymm
  · refine le_iInf₂ fun β hβ => ?_
    obtain ⟨δ, hδ⟩ := native_path_of_planar_curve R q hp β hβ
    exact (iInf_le (fun η : Path a b => phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η)
      δ).trans hδ.le
  · refine le_iInf fun δ => ?_
    by_cases htop : phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨K, hK⟩ := nativeH_lipschitz_of_length_lt_top
      (qH : UpperHalfPlane → ℂ → ℂ) δ (lt_top_iff_ne_top.mpr htop)
    let β : LRCurve := ⟨fun u : ℝ => (δ.extend u : ℂ), fun _ _ =>
      ⟨K, Icc (0 : ℝ) 1,
        Filter.mem_of_superset self_mem_nhdsWithin Ioo_subset_Icc_self, hK⟩⟩
    have hβ : IsPathIn upperHalf (a : ℂ) (b : ℂ) β := by
      refine ⟨⟨K, hK⟩, ?_, ?_, ?_⟩
      · exact congrArg UpperHalfPlane.coe δ.extend_zero
      · exact congrArg UpperHalfPlane.coe δ.extend_one
      · rintro z ⟨u, _, rfl⟩
        exact (δ.extend u).im_pos
    have hlen := liftedQuadraticLengthOn_eq_integral_of_lipschitz R q hp a b δ 0 1
      le_rfl zero_lt_one le_rfl ⟨K, hK⟩
    have hβlen : β.rhoLength (phiDensity ψ) =
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ := by
      simpa only [LRCurve.rhoLength, β, phiLengthPath] using hlen.symm
    exact (iInf₂_le β hβ).trans hβlen.le

/-- An actual finite non-pausing native local geodesic gives the identical
planar curve required by the proved natural-coordinate straightening theorem. -/
theorem native_finite_localGeodesic_planar
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ < ⊤ →
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) δ →
        NativePathHasNoPause δ →
        ∃ β : LRCurve,
          β.toFun = (fun u : ℝ => (δ.extend u : ℂ)) ∧
          IsPhiGeodesic ψ upperHalf β ∧
          (∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
            ∃ u ∈ Icc s t, β.toFun u ≠ β.toFun s) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b δ hfinite hgeo hclock
  obtain ⟨K, hK⟩ := nativeH_lipschitz_of_length_lt_top
    (qH : UpperHalfPlane → ℂ → ℂ) δ hfinite
  let β : LRCurve := ⟨fun u : ℝ => (δ.extend u : ℂ), fun _ _ =>
    ⟨K, Icc (0 : ℝ) 1,
      Filter.mem_of_superset self_mem_nhdsWithin Ioo_subset_Icc_self, hK⟩⟩
  refine ⟨β, rfl, ⟨⟨K, hK⟩, ?_, ?_⟩, ?_⟩
  · rintro z ⟨u, _, rfl⟩
    exact (δ.extend u).im_pos
  · intro t₀ ht₀
    obtain ⟨ε, hε, hlocal⟩ := hgeo t₀ ht₀
    refine ⟨ε, hε, ?_⟩
    intro s hs t ht hleft hst hright
    have hlen := liftedQuadraticLengthOn_eq_integral_of_lipschitz R q hp a b δ s t
      hs.1 hst ht.2 ⟨K, hK.mono (Icc_subset_Icc hs.1 ht.2)⟩
    change (∫⁻ u in Ioo s t, phiDensity ψ (δ.extend u : ℂ) *
      ‖deriv (fun v : ℝ => (δ.extend v : ℂ)) u‖ₑ) = _
    rw [← hlen, hlocal s hs t ht hleft hst hright]
    exact native_lifted_distance_eq_planar_distance R q hp (δ.extend s) (δ.extend t)
  · intro s t hs hst ht
    let sI : unitInterval := ⟨s, hs, hst.le.trans ht⟩
    let tI : unitInterval := ⟨t, hs.trans hst.le, ht⟩
    obtain ⟨u, hu, hne⟩ := hclock sI tI hst
    refine ⟨(u : ℝ), hu, ?_⟩
    change (δ.extend (u : ℝ) : ℂ) ≠ (δ.extend s : ℂ)
    rw [δ.extend_apply u.property, δ.extend_apply sI.property]
    exact fun he => hne (UpperHalfPlane.coe_injective he)

end LowDimensionalTopology.Geometry.Teichmuller
