module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscHarmonic
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

/-! # Actual compact-surface harmonic directions in the source disc model -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces QuadraticBergman Hyperbolic WeightedQuadraticBergman WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

/-- The source holomorphic coefficient includes the factor one quarter forced
by the curvature minus one disc density. -/
def cayleyQuadratic (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    (w : ℂ) : ℂ :=
  inverseCayleyPullback (uniformizedQuadratic R p q) w / 4

/-- The original harmonic coefficient has exactly the source disc form. -/
theorem cayleyBeltrami_coefficient (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyBeltrami (coefficient R p q) w =
      (1 - ‖w‖ ^ 2) ^ 2 * conj (cayleyQuadratic R p q w) := by
  have hpos : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hw
  have ha : inverseCayleyDerivative w ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (inverseCayley_denom_ne_zero
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))))
  have hh := inverseCayley_weight hw
  change (inverseCayleyFormula w).im ^ 2 =
    (1 - ‖w‖ ^ 2) ^ 2 / 4 * ‖inverseCayleyDerivative w‖ ^ 2 at hh
  have hhC : ((inverseCayleyFormula w).im : ℂ) ^ 2 =
      (((1 - ‖w‖ ^ 2) ^ 2 : ℝ) : ℂ) / 4 *
        (inverseCayleyDerivative w * conj (inverseCayleyDerivative w)) := by
    rw [← Complex.ofReal_pow, hh, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.mul_conj']
    simp only [Complex.ofReal_pow]
  simp only [cayleyBeltrami, SourceKernel.upperExtension, dite_eq_left hpos,
    coefficient_eq_uniformized, UpperHalfPlane.mk_im, cayleyQuadratic,
    inverseCayleyPullback, map_div₀, map_mul, map_pow,
    map_ofNat]
  rw [hhC]
  push_cast
  field_simp [ha]

include hp in
/-- Each actual original quadratic differential supplies the source bounded
harmonic disc hypothesis, with its true holomorphic witness and no L² assumption. -/
theorem isHarmonicD_cayleyBeltrami_coefficient
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) :
    TakhtajanTeo.IsHarmonicD (cayleyBeltrami (coefficient R p q)) := by
  have hhol : DifferentiableOn ℂ (uniformizedQuadratic R p q) LiZhongQC.upperHalf := by
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    exact LiZhongQC.utm_liftQD_differentiableOn q.property hp
  have hφ : DifferentiableOn ℂ (cayleyQuadratic R p q)
      (Metric.ball (0 : ℂ) 1) :=
    (inverseCayleyPullback_holomorphic hhol).div_const 4
  obtain ⟨M, _, hM⟩ := uniformizedQuadratic_weightedBound R p hp q
  refine ⟨cayleyQuadratic R p q, hφ, ⟨M, ?_⟩, ?_⟩
  · intro w hw
    have hwD : w ∈ Metric.ball (0 : ℂ) 1 := hw
    have hpos : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hwD
    have ha : inverseCayleyDerivative w ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (pow_ne_zero 2 (inverseCayley_denom_ne_zero
          (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hwD))))
    have hphase : ‖conj (inverseCayleyDerivative w) / inverseCayleyDerivative w‖ = 1 := by
      rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]
    have hn : ‖(1 - ‖w‖ ^ 2) ^ 2 * cayleyQuadratic R p q w‖ =
        ‖cayleyBeltrami (coefficient R p q) w‖ := by
      rw [cayleyBeltrami_coefficient R p q hwD]
      simp only [norm_mul, Complex.norm_conj]
    rw [hn, cayleyBeltrami, SourceKernel.upperExtension, dite_eq_left hpos, norm_mul, hphase,
      mul_one, norm_coefficient]
    exact hM (inverseCayleyFormula w) hpos
  · intro w hw
    exact cayleyBeltrami_coefficient R p q hw

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
