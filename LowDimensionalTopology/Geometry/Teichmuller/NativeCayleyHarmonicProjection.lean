module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscWPDefinitions
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHarmonicAhlforsWeill
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonCayleyPairing
public import LowDimensionalTopology.Geometry.Teichmuller.WeightedQuadraticBergmanDiskReproduction
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S23_QCOnSurfaces

/-! # The source disc projector is the actual native harmonic projection

The unchanged compatible coefficient enters the literal upper-half-plane Bers
integral. Its actual Cayley phase and the existing fourth-order kernel
covariance identify the source projector with the native Ahlfors-Weill
coefficient pointwise, and hence with the native harmonic projection almost
everywhere. No global-disc hyperbolic L2 hypothesis is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NativePetersson

open Surfaces GammaMeasurableBeltrami Hyperbolic LiZhongQC
open WeilPetersson WeilPetersson.SourceKernel WeightedQuadraticBergman QuadraticBergman

private theorem inverseCayley_complexIntegral (f : ℂ → ℂ) :
    (∫ z in upperHalf, f z) =
      ∫ z in unitDisc,
        (‖inverseCayleyDerivative z‖ ^ 2 : ℝ) • f (inverseCayleyFormula z) := by
  rw [show upperHalf = {z : ℂ | 0 < z.im} from rfl,
    show unitDisc = Metric.ball (0 : ℂ) 1 from rfl]
  simpa only [inverseCayley_image_disk, inverseCayley_jacobian] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume
      (f := inverseCayleyFormula) (f' := inverseCayleyRealFDeriv) measurableSet_ball
      (fun z hz => (hasFDerivAt_inverseCayley_real
        (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))).hasFDerivWithinAt)
      inverseCayley_injOn_disk f)

private theorem harmonicProjD_eq_diskKernel (μ : ℂ → ℂ) (w : ℂ) :
    TakhtajanTeo.harmonicProjD μ w =
      (diskWeight w : ℂ) * ∫ z in unitDisc, μ z * diskQuadraticKernel w z := by
  have hweight : (diskWeight w : ℂ) = (1 - (‖w‖ : ℂ) ^ 2) ^ 2 / 4 := by
    change (((1 - ‖w‖ ^ 2) ^ 2 / 4 : ℝ) : ℂ) = _
    push_cast
    rfl
  unfold TakhtajanTeo.harmonicProjD
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  dsimp only [diskQuadraticKernel]
  rw [hweight, mul_comm (conj w) z]
  ring

private theorem inverseCayleyDerivative_ne_zero {w : ℂ} (hw : w ∈ unitDisc) :
    inverseCayleyDerivative w ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (pow_ne_zero 2 (inverseCayley_denom_ne_zero
      (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))))

private theorem harmonicProjD_cayley_kernel (μ : ℍ → ℂ)
    {w : ℂ} (hw : w ∈ unitDisc) :
    TakhtajanTeo.harmonicProjD (cayleyBeltrami μ) w =
      ((inverseCayleyFormula w).im : ℂ) ^ 2 *
        (conj (inverseCayleyDerivative w) / inverseCayleyDerivative w) *
          ∫ z in upperHalf,
            upperExtension μ z * halfPlaneQuadraticKernel (inverseCayleyFormula w) z := by
  have hweight := inverseCayley_weight hw
  change (inverseCayleyFormula w).im ^ 2 =
    (diskWeight w : ℝ) * ‖inverseCayleyDerivative w‖ ^ 2 at hweight
  have hweightC := congrArg (fun x : ℝ => (x : ℂ)) hweight
  push_cast at hweightC
  have hnorm (z : ℂ) : (‖inverseCayleyDerivative z‖ : ℂ) ^ 2 =
      inverseCayleyDerivative z * conj (inverseCayleyDerivative z) :=
    (Complex.mul_conj' _).symm
  rw [hnorm w] at hweightC
  rw [harmonicProjD_eq_diskKernel, inverseCayley_complexIntegral,
    ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [cayleyBeltrami, inverseCayley_kernel_covariance hw hz, Complex.real_smul,
    hweightC]
  simp only [map_pow, Complex.ofReal_pow]
  rw [hnorm z]
  field_simp [inverseCayleyDerivative_ne_zero hw, inverseCayleyDerivative_ne_zero hz]

/-- The unchanged compatible input has exactly the source projector value
given by the native integral section, at every point of the disc. -/
theorem harmonicProjD_cayleyBeltrami_eq_ahlforsWeillCoefficient
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (μ : GammaMeasurableBeltrami.Space Γ)
    {w : ℂ} (hw : w ∈ unitDisc) :
    TakhtajanTeo.harmonicProjD (cayleyBeltrami μ.val) w =
      cayleyBeltrami
        (BersWeighted.ahlforsWeillCoefficient (BersWeighted.automorphicIntegralOperator hΓ μ)) w := by
  have hwU : 0 < (inverseCayleyFormula w).im := inverseCayley_mapsTo hw
  have hwL : conj (inverseCayleyFormula w) ∈ lowerHalf := by
    change (conj (inverseCayleyFormula w)).im < 0
    rw [Complex.conj_im]
    exact neg_lt_zero.mpr hwU
  have hinner : (∫ z in upperHalf,
      upperExtension μ.val z * halfPlaneQuadraticKernel (inverseCayleyFormula w) z) =
      (12 / Real.pi : ℂ) * ∫ z in upperHalf,
        planeRepresentative μ.val z / (z - conj (inverseCayleyFormula w)) ^ 4 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun isOpen_upperHalf.measurableSet
    intro z _
    dsimp only [halfPlaneQuadraticKernel]
    rw [show upperExtension μ.val = planeRepresentative μ.val from rfl,
      show (conj (inverseCayleyFormula w) - z) ^ 4 =
        (z - conj (inverseCayleyFormula w)) ^ 4 by ring]
    ring
  rw [harmonicProjD_cayley_kernel μ.val hw, hinner]
  simp only [cayleyBeltrami, upperExtension, dite_eq_left hwU,
    BersWeighted.ahlforsWeillCoefficient, UpperHalfPlane.mk_im,
    BersWeighted.Automorphic.toSource_apply, BersWeighted.automorphicIntegralOperator_val]
  rw [BersWeighted.integralOperator_decode_eqOn μ hwL, bersDerivative]
  ring

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius)) (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

/-- The source projector of the same actual Cayley coefficient is the
Cayley coefficient of the native harmonic projection almost everywhere. -/
theorem harmonicProjD_cayleyBeltrami_eq_harmonicProjection_ae
    (hΓ : IsFuchsian Γ) (μ : GammaMeasurableBeltrami.Space Γ) :
    TakhtajanTeo.harmonicProjD (cayleyBeltrami μ.val) =ᵐ[volume.restrict unitDisc]
      cayleyBeltrami (harmonicProjection R P p hp F hF μ).val := by
  let φ := BersWeighted.automorphicIntegralOperator hΓ μ
  have hproj : ((harmonicProjection R P p hp F hF μ).val : ℍ → ℂ) =ᵐ[volume]
      BersWeighted.ahlforsWeillCoefficient φ := by
    rw [harmonicProjection_eq_ahlforsWeill_integral R P p hp F hF hΓ μ]
    exact BersWeighted.ahlforsWeill_coe_ae φ
  have hplane : upperExtension (harmonicProjection R P p hp F hF μ).val =ᵐ[
      volume.restrict upperHalf] upperExtension (BersWeighted.ahlforsWeillCoefficient φ) := by
    apply ae_plane_iff.mpr
    filter_upwards [hproj] with z hz
    dsimp only [upperExtension]
    split_ifs with h
    · exact hz
    · exact (h z.coe_im_pos).elim
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  filter_upwards [s23_c2_ae_pullback hI
    s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane,
    ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  have hInv : cayleyInv w = inverseCayleyFormula w := by
    simp only [cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hInv] at hw
  rw [harmonicProjD_cayleyBeltrami_eq_ahlforsWeillCoefficient hΓ μ hwD]
  exact congrArg (fun c : ℂ => c *
    (conj (inverseCayleyDerivative w) / inverseCayleyDerivative w)) hw.symm

end LowDimensionalTopology.Geometry.Teichmuller.NativePetersson
