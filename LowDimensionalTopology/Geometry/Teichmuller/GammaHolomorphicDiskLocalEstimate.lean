/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.GammaNormalizedLiftDistance
public import LowDimensionalTopology.Geometry.Teichmuller.RoydenKobayashiUpperBound
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.Disk.SchwarzPickDistance

/-! An unconditional local factor-three estimate for an actual
holomorphic disk in the original Gamma Bers manifold. The outer Bers
bound and Banach Schwarz give the factor three after the full
Ahlfors-Weill half-unit section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped UpperHalfPlane Manifold ContDiff Complex.UnitDisc ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces LiZhongQC GammaMeasurableBeltrami Hyperbolic

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)

local notation "hfree" => s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "BC" => gammaBersCoordinates R hg hR hΓ hfree hp
local notation "W" => weightedLinearBersCoordinates R hg hR hP hΓ hp
local notation "o" => TeichGamma.origin Γ

private theorem weighted_coordinate_bound (a : TeichGamma Γ) :
    let := R.toRiemannAtlas.toChartedSpace
    ‖(W).symm (BC a)‖ ≤ (3 / 2 : ℝ) := by
  let := R.toRiemannAtlas.toChartedSpace
  apply BersWeighted.Automorphic.norm_le_of_bersNormL_le _ (by norm_num)
  have he := weightedBersEmbedding_toSource R hg hR hΓ hfree hp
    ((gammaEquiv R hg hR hP hΓ hfree hp).symm a)
  rw [Equiv.apply_symm_apply] at he
  have he' : (((W).symm (BC a)).toSource : ℂ → ℂ) = bersMapGamma Γ a := he
  rw [he']
  exact (bersMapGamma_mem hΓ a).2.1.le

private theorem weighted_coordinate_origin :
    let := R.toRiemannAtlas.toChartedSpace
    (W).symm (BC o) = 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  have ho : (gammaEquiv R hg hR hP hΓ hfree hp).symm o = basePoint R := by
    rw [← gammaEquiv_basePoint R hg hR hP hΓ hfree hp, Equiv.symm_apply_apply]
  change (W).symm (bersCoordinates R hg hR hP hΓ hfree hp
    ((gammaEquiv R hg hR hP hΓ hfree hp).symm o)) = 0
  rw [ho, bersCoordinates_basePoint]
  exact ContinuousLinearEquiv.map_zero (W).symm

private theorem logFraction_mono_three {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ Real.log ((1 + s) / (1 - s)) := by
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - r) (by linarith : 0 < 1 - s)).mpr
  nlinarith

/-- The original full-log distance from the identity-marked center of an
actual holomorphic disk satisfies the explicit local factor-three bound. -/
theorem gamma_holomorphicDisk_origin_local_three_bound :
    let := R.toRiemannAtlas.toChartedSpace
    let := gammaQCMetricSpace R hg hR hΓ hfree hp
    let := gammaBersChartedSpace R hg hR hΓ hfree hp
    let := gammaBers_isManifold R hg hR hΓ hfree hp
    ∀ (f : ℂ → TeichGamma Γ),
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Z) ω f (ball 0 1) → f 0 = o →
      ∀ t : ℂ, ‖t‖ < 1 / 3 →
        2 * teichDistanceGamma (f 0) (f t) ≤
          Real.log ((1 + 3 * ‖t‖) / (1 - 3 * ‖t‖)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  dsimp only
  intro f hf hf0 t ht
  let φ : ℂ → BersWeighted.Automorphic Γ := fun z => (W).symm (BC (f z))
  have hφ0 : φ 0 = 0 := by
    change (W).symm (BC (f 0)) = 0
    rw [hf0]
    exact weighted_coordinate_origin R hg hR hΓ hp
  have hφhol : DifferentiableOn ℂ φ (ball 0 1) := by
    have hc : ContMDiff 𝓘(ℂ, Z) 𝓘(ℂ, BersWeighted.Automorphic Γ) ω
        (fun a : TeichGamma Γ => (W).symm (BC a)) :=
      (W).symm.toContinuousLinearMap.contDiff.comp_contMDiff
        (gammaBersCoordinates_contMDiff R hg hR hΓ hp)
    exact (hc.comp_contMDiffOn hf).contDiffOn.differentiableOn (by simp)
  have hφbound (z : ℂ) : ‖φ z‖ ≤ (3 / 2 : ℝ) := weighted_coordinate_bound R hg hR hΓ hp (f z)
  have ht1 : ‖t‖ < 1 := by linarith
  have hschwarz : ‖φ t‖ ≤ (3 / 2 : ℝ) * ‖t‖ := by
    have hmap : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) (3 / 2)) := by
      intro z _
      rw [hφ0]
      exact mem_closedBall_zero_iff.mpr (hφbound z)
    simpa only [hφ0, dist_zero_right, div_one] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hφhol hmap (mem_ball_zero_iff.mpr ht1)
  have hφsmall : ‖φ t‖ < 1 / 2 := by nlinarith
  have hμnorm : ‖BersWeighted.ahlforsWeill (φ t)‖ ≤ 3 * ‖t‖ :=
    (BersWeighted.norm_ahlforsWeill_le (φ t)).trans (by nlinarith)
  have hμsmall : ‖BersWeighted.ahlforsWeill (φ t)‖ < 1 := hμnorm.trans_lt (by nlinarith)
  let μ : Ball Γ := ⟨BersWeighted.ahlforsWeill (φ t), mem_ball_zero_iff.mpr hμsmall⟩
  have hproj : gammaCoefficientProjectionBall μ = f t := by
    apply (gammaBersCoordinates_isOpenEmbedding R hg hR hΓ hfree hp).injective
    have hc := coefficientProjectionBall_coordinates R hg hR hP hΓ hfree hp μ
    change BC (gammaCoefficientProjectionBall μ) = W (BersWeighted.automorphicProjection hΓ μ.val)
      at hc
    have hβ : BersWeighted.automorphicProjection hΓ μ.val = φ t :=
      BersWeighted.automorphicProjection_ahlforsWeill hΓ (φ t) hφsmall
    exact hc.trans ((congrArg W hβ).trans ((W).apply_symm_apply (BC (f t))))
  rw [hf0, ← hproj]
  exact (gamma_origin_projection_distance_le R hg hR hΓ hp μ).trans
    (logFraction_mono_three (norm_nonneg _) hμnorm (by nlinarith))

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
