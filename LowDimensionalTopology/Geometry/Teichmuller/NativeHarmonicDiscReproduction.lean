module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscWPDefinitions
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicCayleyIdentification
public import LowDimensionalTopology.Geometry.Teichmuller.HalfPlaneQuadraticReproduction
public import LowDimensionalTopology.Geometry.Teichmuller.WeightedQuadraticBergmanDiskReproduction

/-! # The source projector fixes the original finite-type disc directions

The existing compact-surface reproducing integral and the literal Cayley
kernel covariance apply to the actual original quadratic differentials.
No full-disc hyperbolic L2 premise is added to an automorphic lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami

open Surfaces QuadraticBergman Hyperbolic WeightedQuadraticBergman WeilPetersson

private theorem inverseCayley_complexIntegral (f : ℂ → ℂ) :
    (∫ z in {z : ℂ | 0 < z.im}, f z) =
      ∫ z in Metric.ball (0 : ℂ) 1,
        (‖inverseCayleyDerivative z‖ ^ 2 : ℝ) • f (inverseCayleyFormula z) := by
  simpa only [inverseCayley_image_disk, inverseCayley_jacobian] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume
      (f := inverseCayleyFormula) (f' := inverseCayleyRealFDeriv) measurableSet_ball
      (fun z hz => (hasFDerivAt_inverseCayley_real
        (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))).hasFDerivWithinAt)
      inverseCayley_injOn_disk f)

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup GammaMeasurableBeltrami.Deck} (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

include hp in
/-- The actual compact-surface coefficient has the literal disc kernel
formula after its true quadratic Cayley pullback. -/
theorem inverseCayley_uniformizedQuadratic_reproducing
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    inverseCayleyPullback (uniformizedQuadratic R p q) w =
      ∫ z in Metric.ball (0 : ℂ) 1,
        (diskWeight z : ℂ) * inverseCayleyPullback (uniformizedQuadratic R p q) z *
          conj (diskQuadraticKernel w z) := by
  have hhol : DifferentiableOn ℂ (uniformizedQuadratic R p q) LiZhongQC.upperHalf := by
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    exact LiZhongQC.utm_liftQD_differentiableOn q.property hp
  have hr := (automorphicQuadratic_reproducing_kernel R p hp
    (uniformizedQuadratic R p q) hhol
    (uniformizedQuadratic_automorphic R p hp q)
    (inverseCayleyFormula w) (inverseCayley_mapsTo hw)).2
  unfold inverseCayleyPullback
  rw [hr, ← integral_mul_const]
  rw [show LiZhongQC.upperHalf = {z : ℂ | 0 < z.im} from rfl,
    inverseCayley_complexIntegral]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  have hweight := inverseCayley_weight hz
  change (inverseCayleyFormula z).im ^ 2 =
    (diskWeight z : ℝ) * ‖inverseCayleyDerivative z‖ ^ 2 at hweight
  have hweightC := congrArg (fun x : ℝ => (x : ℂ)) hweight
  push_cast at hweightC
  have hnorm : (‖inverseCayleyDerivative z‖ : ℂ) ^ 2 =
      inverseCayleyDerivative z * conj (inverseCayleyDerivative z) :=
    (Complex.mul_conj' _).symm
  rw [hnorm] at hweightC
  dsimp only
  rw [Complex.real_smul, inverseCayley_kernel_covariance hw hz, hweightC]
  simp only [map_mul, map_pow, Complex.conj_conj]
  push_cast
  rw [hnorm]
  ring

include hp in
/-- The exact holomorphic witness, with its required factor one quarter,
has the same literal reproducing formula on the whole disc. -/
theorem cayleyQuadratic_reproducing
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyQuadratic R p q w =
      ∫ z in Metric.ball (0 : ℂ) 1,
        (diskWeight z : ℂ) * cayleyQuadratic R p q z * conj (diskQuadraticKernel w z) := by
  unfold cayleyQuadratic
  rw [inverseCayley_uniformizedQuadratic_reproducing R p hp q hw, ← integral_div]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  ring

include hp in
/-- The unchanged source harmonic projector fixes each actual original
finite-type direction pointwise, using compact-surface reproduction. -/
theorem harmonicProjD_cayleyBeltrami_coefficient
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TakhtajanTeo.harmonicProjD (cayleyBeltrami (coefficient R p q)) w =
      cayleyBeltrami (coefficient R p q) w := by
  have hrep := cayleyQuadratic_reproducing R p hp q hw
  have hconj := congrArg conj hrep
  rw [← integral_conj] at hconj
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinner : (∫ z in Metric.ball (0 : ℂ) 1,
      cayleyBeltrami (coefficient R p q) z / (1 - z * conj w) ^ 4) =
        (Real.pi / 3 : ℂ) * conj (cayleyQuadratic R p q w) := by
    rw [hconj, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    have hd := diskKernel_denom_ne_zero hw hz
    have hd' : 1 - z * conj w ≠ 0 := by simpa only [mul_comm] using hd
    have hweightC : (diskWeight z : ℂ) = (1 - (‖z‖ : ℂ) ^ 2) ^ 2 / 4 := by
      change (((1 - ‖z‖ ^ 2) ^ 2 / 4 : ℝ) : ℂ) = _
      push_cast
      rfl
    dsimp only
    rw [cayleyBeltrami_coefficient R p q hz]
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [hweightC]
    dsimp only [diskQuadraticKernel]
    field_simp [hπ, hd, hd']
    ring
  unfold TakhtajanTeo.harmonicProjD
  rw [show LiZhongQC.unitDisc = Metric.ball (0 : ℂ) 1 from rfl]
  rw [hinner, cayleyBeltrami_coefficient R p q hw]
  field_simp [hπ]

end LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicBeltrami
