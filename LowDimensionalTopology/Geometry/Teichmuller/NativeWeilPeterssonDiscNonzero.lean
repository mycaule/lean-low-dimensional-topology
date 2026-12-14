module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyProjectedTranslation
public import LowDimensionalTopology.Geometry.Teichmuller.NativeCayleyFundamentalImage
public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscPeterssonPairing
public import LowDimensionalTopology.External.LiZhongQC.Ch03.S14_PoincareMetric

/-! # The actual source WP pairing at an arbitrary compatible coefficient

The source's selected domain is transported by its actual normalized map.
The same normalization automorphism identifies both projected directions,
and the actual native image of that selected domain is a fundamental domain
for the same full deformed group. Conformal change of variables and the
existing Petersson domain independence therefore identify the full nonzero
pairing. No regularity of a parameter family is asserted.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson

private theorem conformal_disc_rho_jacobian {A : ℂ → ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc) {z : ℂ} (hz : z ∈ unitDisc) :
    TakhtajanTeo.rho (A z) * ‖deriv A z‖ ^ 2 = TakhtajanTeo.rho z := by
  have h := (poincareDensity_well_defined isOpen_ball hA
    (isConformalOnto_id unitDisc) hz).1
  simp only [deriv_id, id_eq, norm_one, mul_one] at h
  unfold TakhtajanTeo.rho
  calc
    _ = (2 * ‖deriv A z‖ / (1 - ‖A z‖ ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow]
      ring
    _ = (2 / (1 - ‖z‖ ^ 2)) ^ 2 := congrArg (fun r : ℝ => r ^ 2) h
    _ = _ := by
      rw [div_pow]
      norm_num

theorem conformal_disc_pairing {A f g u v : ℂ → ℂ} {S : Set ℂ}
    (hA : IsConformalOnto A unitDisc unitDisc)
    (hS : MeasurableSet S) (hSD : S ⊆ unitDisc)
    (hf : ∀ᵐ z ∂(volume.restrict unitDisc),
      f (A z) * (conj (deriv A z) / deriv A z) = u z)
    (hg : ∀ᵐ z ∂(volume.restrict unitDisc),
      g (A z) * (conj (deriv A z) / deriv A z) = v z) :
    (∫ z in A '' S, f z * conj (g z) * TakhtajanTeo.rho z) =
      ∫ z in S, u z * conj (v z) * TakhtajanTeo.rho z := by
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := A)
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv A z)).restrictScalars ℝ)
    hS
    (fun z hz => ((hA.1.differentiableAt (isOpen_ball.mem_nhds (hSD hz))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt)
    (hA.2.1.mono hSD) (fun z => f z * conj (g z) * TakhtajanTeo.rho z)
  refine hchange.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSD hf,
    ae_restrict_of_ae_restrict_of_subset hSD hg, ae_restrict_mem hS] with z hfz hgz hz
  have hd : deriv A z ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hA.1 hA.2.1 (hSD hz)
  have hcd : conj (deriv A z) ≠ 0 := star_ne_zero.mpr hd
  have hpair : f (A z) * conj (g (A z)) = u z * conj (v z) := by
    rw [← hfz, ← hgz]
    simp only [map_mul, map_div₀, Complex.conj_conj]
    field_simp [hd, hcd]
  have hρ := conformal_disc_rho_jacobian hA (hSD hz)
  simp only [det_restrictScalars_toSpanSingleton]
  rw [abs_of_nonneg (sq_nonneg ‖deriv A z‖), Complex.real_smul]
  calc
    _ = (f (A z) * conj (g (A z))) *
        ((TakhtajanTeo.rho (A z) * ‖deriv A z‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    _ = _ := by rw [hρ, hpair]

private theorem cayleyBeltrami_congr_ae {μ η : ℍ → ℂ}
    (h : μ =ᵐ[volume] η) :
    cayleyBeltrami μ =ᵐ[volume.restrict unitDisc] cayleyBeltrami η := by
  have hplane : SourceKernel.upperExtension μ =ᵐ[volume.restrict upperHalf]
      SourceKernel.upperExtension η := by
    apply ae_plane_iff.mpr
    filter_upwards [h] with z hz
    dsimp only [SourceKernel.upperExtension]
    split_ifs with hzU
    · exact hz
    · exact (hzU z.coe_im_pos).elim
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  filter_upwards [s23_c2_ae_pullback hI
    s35a_x_isConformalOnto_cayleyInv.2.2.subset hplane] with w hw
  have hInv : cayleyInv w = inverseCayleyFormula w := by
    simp only [cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hInv] at hw
  exact congrArg (fun c : ℂ => c *
    (conj (WeightedQuadraticBergman.inverseCayleyDerivative w) /
      WeightedQuadraticBergman.inverseCayleyDerivative w)) hw

universe u

private theorem harmonicProjection_cayley_integral_eq_pairing
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck}
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius)) (p : ℍ → X)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    (hΓ : IsFuchsian Γ) {S : Set ℂ}
    (hS : TakhtajanTeo.IsFundDomainOn (DiskPoincare.liftedDiscGroup Γ) unitDisc S)
    (μ η : Space Γ) :
    (∫ z in S, cayleyBeltrami (NativePetersson.harmonicProjection R P p hp F hF μ).val z *
        conj (cayleyBeltrami (NativePetersson.harmonicProjection R P p hp F hF η).val z) *
        TakhtajanTeo.rho z) =
      beltramiPairing F (NativePetersson.harmonicProjection R P p hp F hF μ).val
        (NativePetersson.harmonicProjection R P p hp F hF η).val := by
  let q := NativePetersson.toQuadratic R P p hp F hF
    (NativePetersson.rieszQuadratic R P p hp F hF μ)
  let r := NativePetersson.toQuadratic R P p hp F hF
    (NativePetersson.rieszQuadratic R P p hp F hF η)
  have hμ : (NativePetersson.harmonicProjection R P p hp F hF μ).val =ᵐ[volume]
      NativeHarmonicBeltrami.coefficient R p q := by
    rw [NativePetersson.harmonicProjection_apply]
    exact NativeHarmonicBeltrami.ofQuadratic_coe_ae R p hp q
  have hη : (NativePetersson.harmonicProjection R P p hp F hF η).val =ᵐ[volume]
      NativeHarmonicBeltrami.coefficient R p r := by
    rw [NativePetersson.harmonicProjection_apply]
    exact NativeHarmonicBeltrami.ofQuadratic_coe_ae R p hp r
  calc
    _ = ∫ z in S, cayleyBeltrami (NativeHarmonicBeltrami.coefficient R p q) z *
        conj (cayleyBeltrami (NativeHarmonicBeltrami.coefficient R p r) z) *
        TakhtajanTeo.rho z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS.2.1 (cayleyBeltrami_congr_ae hμ),
        ae_restrict_of_ae_restrict_of_subset hS.2.1 (cayleyBeltrami_congr_ae hη)] with z hz hz'
      rw [hz, hz']
    _ = TakhtajanTeo.innerGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami (NativeHarmonicBeltrami.coefficient R p q))
        (cayleyBeltrami (NativeHarmonicBeltrami.coefficient R p r)) :=
      (TakhtajanTeo.innerGamma_eq_integral
        (DiskPoincare.liftedDiscGroup_sourceFuchsian Γ hΓ) hS
        (NativeHarmonicBeltrami.isGammaInvD_cayleyBeltrami_coefficient R p hp q)
        (NativeHarmonicBeltrami.isGammaInvD_cayleyBeltrami_coefficient R p hp r)).symm
    _ = beltramiPairing F (NativeHarmonicBeltrami.coefficient R p q)
        (NativeHarmonicBeltrami.coefficient R p r) :=
      NativeHarmonicBeltrami.innerGamma_cayley_coefficient_eq_pairing R P p hp hΓ F hF q r
    _ = _ := by
      unfold WeilPetersson.beltramiPairing WeilPetersson.weightedPairing
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_hyperbolic_iff.mp hμ),
        ae_restrict_of_ae (ae_hyperbolic_iff.mp hη)] with z hz hz'
      rw [hz, hz']

variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hgenus : R.HasGenus g) (hΓ : IsFuchsian Γ) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "pY" => deformedTargetCover R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν

/-- The source's literal nonzero pairing on the image of its same selected
domain is the native pairing of the same actual transported directions.
The source coefficient may be any representative equal almost everywhere
to the actual Cayley coefficient. No parameter-family smoothness is assumed. -/
theorem gGamma_cayley_eq_nativeHarmonicPairing
    (hfree : ActsFreely Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    (μ η : Space Γ) :
    TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami μ.val) (cayleyBeltrami η.val) κ =
      beltramiPairing F
        (NativePetersson.harmonicProjection Y P pY hpY F hF (gammaDerivative hΓ ν μ)).val
        (NativePetersson.harmonicProjection Y P pY hpY F hF (gammaDerivative hΓ ν η)).val := by
  obtain ⟨A, hA, hWA⟩ := nativeCayleyMap_source_normalization_of_ae ν κ hκae
  let S := nativeCayleyMap ν '' TakhtajanTeo.fundDomainOn (DiskPoincare.liftedDiscGroup Γ) unitDisc
  have hS : TakhtajanTeo.IsFundDomainOn
      (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν)) unitDisc S :=
    nativeCayleyMap_chosenFundDomain_image hΓ hfree ν
  have hdom : TakhtajanTeo.wD κ ''
      TakhtajanTeo.fundDomainOn (DiskPoincare.liftedDiscGroup Γ) unitDisc = A '' S := by
    dsimp only [S]
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    exact hWA z (TakhtajanTeo.fundDomainOn_subset _ _ hz)
  unfold TakhtajanTeo.gGamma
  rw [hdom]
  calc
    _ = ∫ z in S,
        cayleyBeltrami (NativePetersson.harmonicProjection Y P pY hpY F hF
          (gammaDerivative hΓ ν μ)).val z *
        conj (cayleyBeltrami (NativePetersson.harmonicProjection Y P pY hpY F hF
          (gammaDerivative hΓ ν η)).val z) * TakhtajanTeo.rho z :=
      conformal_disc_pairing hA hS.1 hS.2.1
        (harmonicProjD_RnmD_eq_nativeHarmonicTransport_ae
          R hp hgenus hΓ ν P F hF κ hκae A hA hWA μ)
        (harmonicProjD_RnmD_eq_nativeHarmonicTransport_ae
          R hp hgenus hΓ ν P F hF κ hκae A hA hWA η)
    _ = _ := harmonicProjection_cayley_integral_eq_pairing Y P pY hpY F hF
      (deformedGroup_spec hΓ ν).1 hS (gammaDerivative hΓ ν μ) (gammaDerivative hΓ ν η)

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
