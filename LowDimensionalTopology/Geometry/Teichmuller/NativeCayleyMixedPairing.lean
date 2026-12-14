module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonDiscNonzero
public import LowDimensionalTopology.Geometry.Teichmuller.HarmonicHermitianCompatibility

/-! # The actual mixed Petersson pairing on an arbitrary genuine image domain

Compatibility cancels the two Beltrami phases almost everywhere. The existing
source domain-independence theorem then applies to the actual weighted density,
including one unprojected compatible direction. Native self-adjointness gives
the resulting mixed formula for the unchanged source gGamma.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson

open GammaMeasurableBeltrami LiZhongQC Hyperbolic WeightedQuadraticBergman

variable {Γ : Subgroup Deck}

private theorem compatible_planar_product_deck_ae (μ η : Space Γ)
    (γ : Deck) (hγ : γ ∈ Γ) :
    ∀ᵐ z ∂(volume.restrict upperHalf),
      planeRepresentative μ.val (h36p_m γ z) * conj (planeRepresentative η.val (h36p_m γ z)) =
        planeRepresentative μ.val z * conj (planeRepresentative η.val z) := by
  apply ae_plane_iff.mpr
  filter_upwards [(mem_compatibleSubmodule_iff μ.val).1 μ.property γ hγ,
    (mem_compatibleSubmodule_iff η.val).1 η.property γ hγ] with z hμ hη
  simp only [h36p_m_coe, planeRepresentative_coe]
  have hcancel : phase γ z * conj (phase γ z) = 1 := by
    rw [Complex.mul_conj', norm_phase γ z]
    norm_num
  calc
    μ.val (γ • z) * conj (η.val (γ • z)) =
        (phase γ z * conj (phase γ z)) * (μ.val (γ • z) * conj (η.val (γ • z))) := by
      rw [hcancel, one_mul]
    _ = (phase γ z * μ.val (γ • z)) * conj (phase γ z * η.val (γ • z)) := by
      simp only [map_mul]
      ring
    _ = μ.val z * conj (η.val z) := by rw [← hμ, ← hη]

private theorem cayley_compatible_product (μ η : Space Γ) {w : ℂ} (hw : w ∈ unitDisc) :
    cayleyBeltrami μ.val w * conj (cayleyBeltrami η.val w) =
      planeRepresentative μ.val (inverseCayleyFormula w) *
        conj (planeRepresentative η.val (inverseCayleyFormula w)) := by
  have hd : inverseCayleyDerivative w ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (inverseCayley_denom_ne_zero
        (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))))
  change (planeRepresentative μ.val (inverseCayleyFormula w) *
      (conj (inverseCayleyDerivative w) / inverseCayleyDerivative w)) *
    conj (planeRepresentative η.val (inverseCayleyFormula w) *
      (conj (inverseCayleyDerivative w) / inverseCayleyDerivative w)) = _
  simp only [map_mul, map_div₀, Complex.conj_conj]
  field_simp [hd, star_ne_zero.mpr hd]

private theorem cayley_compatible_product_invariant_ae (μ η : Space Γ)
    (A : TakhtajanTeo.SL2C) (hA : A ∈ DiskPoincare.liftedDiscGroup Γ) :
    ∀ᵐ w ∂(volume.restrict unitDisc),
      cayleyBeltrami μ.val (TakhtajanTeo.mob A w) *
          conj (cayleyBeltrami η.val (TakhtajanTeo.mob A w)) =
        cayleyBeltrami μ.val w * conj (cayleyBeltrami η.val w) := by
  let a : DiskPoincare.liftedDiscGroup Γ := ⟨A, hA⟩
  obtain ⟨g, hg⟩ := (DiskPoincare.cayleyGroupEquiv Γ).surjective
    (DiskPoincare.liftedDiscProjection Γ a)
  obtain ⟨γ, rfl⟩ := ProjectivePoincare.imageHom_surjective Γ g
  have hrel (w : ℂ) (hw : w ∈ unitDisc) :
      inverseCayleyFormula (TakhtajanTeo.mob A w) =
        h36p_m γ.val (inverseCayleyFormula w) := by
    change inverseCayleyFormula (TakhtajanTeo.mob a.val w) = _
    rw [DiskPoincare.liftedDiscGroup_mob_eq_action Γ a w, ← hg,
      DiskPoincare.action_equiv Γ _ hw,
      ProjectivePoincare.action_image Γ γ (inverseCayley_mapsTo hw),
      inverseCayley_cayley (h36p_m_mem γ.val (inverseCayley_mapsTo hw))]
  have hI : IsKQC cayleyInv unitDisc 1 :=
    isKQC_one_of_conformal isOpen_ball s35a_x_isConformalOnto_cayleyInv
  have hp := s23_c2_ae_pullback hI s35a_x_isConformalOnto_cayleyInv.2.2.subset
    (compatible_planar_product_deck_ae μ η γ.val γ.property)
  have hi : cayleyInv = inverseCayleyFormula := by
    funext z
    simp only [cayleyInv, inverseCayleyFormula, div_eq_mul_inv, mul_assoc]
  rw [hi] at hp
  filter_upwards [hp, ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
  have hAw : TakhtajanTeo.mob A w ∈ unitDisc := mem_ball_zero_iff.mpr
    (TakhtajanTeo.fdD_mob_lt (DiskPoincare.liftedDiscGroup_isSU11 Γ A hA)
      (mem_ball_zero_iff.mp hwD))
  rw [cayley_compatible_product μ η hAw, cayley_compatible_product μ η hwD, hrel w hwD]
  exact hw

/-- The literal first-linear pairing of any two original compatible classes
can be computed on every genuine source domain of their same full disc group. -/
theorem cayley_compatible_integral_eq_pairing
    (hΓ : LiZhongQC.IsFuchsian Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup (Γ.map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)
    {S : Set ℂ}
    (hS : TakhtajanTeo.IsFundDomainOn (DiskPoincare.liftedDiscGroup Γ) unitDisc S)
    (μ η : Space Γ) :
    (∫ z in S, cayleyBeltrami μ.val z * conj (cayleyBeltrami η.val z) * TakhtajanTeo.rho z) =
      WeilPetersson.beltramiPairing F μ.val η.val := by
  have heq : (∫ z in S, cayleyBeltrami μ.val z * conj (cayleyBeltrami η.val z) * TakhtajanTeo.rho z) =
      ∫ z in cayleyRegion F,
        cayleyBeltrami μ.val z * conj (cayleyBeltrami η.val z) * TakhtajanTeo.rho z := by
    apply TakhtajanTeo.fdqD_integral_independent
      (DiskPoincare.liftedDiscGroup_sourceFuchsian Γ hΓ) hS
      (DiskPoincare.cayleyRegion_sourceFundDomain P F hF)
    intro A hA
    filter_upwards [cayley_compatible_product_invariant_ae μ η A hA,
      ae_restrict_mem isOpen_ball.measurableSet] with w hw hwD
    have hSU := DiskPoincare.liftedDiscGroup_isSU11 Γ A hA
    have hden := TakhtajanTeo.fdD_denom_ne hSU (mem_ball_zero_iff.mp hwD)
    have hρ := TakhtajanTeo.gam_rho_mob_jacobian hSU hden
    rw [Complex.real_smul]
    calc
      _ = (cayleyBeltrami μ.val (TakhtajanTeo.mob A w) *
          conj (cayleyBeltrami η.val (TakhtajanTeo.mob A w))) *
          ((TakhtajanTeo.rho (TakhtajanTeo.mob A w) * ‖deriv (TakhtajanTeo.mob A) w‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      _ = _ := by rw [hρ, hw]
  rw [heq, beltramiPairing_eq_cayley_integral F hF.1.measurableSet]
  apply setIntegral_congr_fun (cayleyRegion_measurable F hF.1.measurableSet)
  intro z _
  dsimp only [TakhtajanTeo.rho]
  rw [discAreaDensity_formula]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.WeilPetersson

namespace LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport

open Surfaces GammaMeasurableBeltrami LiZhongQC Hyperbolic WeilPetersson

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hgenus : R.HasGenus g) (hΓ : LiZhongQC.IsFuchsian Γ) (ν : Ball Γ)
    (P : Fuchsian.HalfPlaneFuchsianGroup ((deformedGroup hΓ ν).map realSLMobius))
    (F : Set ℍ) (hF : Fuchsian.IsHalfPlaneFundamentalRegion P F)

local notation "Y" => deformedNativeSurface R hgenus hΓ hp ν
local notation "pY" => deformedTargetCover R hgenus hΓ hp ν
local notation "hpY" => deformedNativeSurface_uniformization R hgenus hΓ hp ν

/-- The unchanged gGamma, including its original chosen domain, is the
actual mixed pairing on any genuine domain for the same deformed full group. -/
theorem gGamma_cayley_eq_mixed_integral
    (hfree : ActsFreely Γ) (κ : ℂ → ℂ)
    (hκae : nativeCayleyCoefficient ν =ᵐ[volume.restrict unitDisc] κ)
    {S : Set ℂ}
    (hS : TakhtajanTeo.IsFundDomainOn
      (DiskPoincare.liftedDiscGroup (deformedGroup hΓ ν)) unitDisc S)
    (μ η : Space Γ) :
    TakhtajanTeo.gGamma (DiskPoincare.liftedDiscGroup Γ)
        (cayleyBeltrami μ.val) (cayleyBeltrami η.val) κ =
      ∫ z in S,
        cayleyBeltrami (NativePetersson.harmonicProjection Y P pY hpY F hF
          (gammaDerivative hΓ ν μ)).val z *
        conj (cayleyBeltrami (gammaDerivative hΓ ν η).val z) * TakhtajanTeo.rho z := by
  exact (gGamma_cayley_eq_nativeHarmonicPairing R hp hgenus hΓ ν P F hF
    hfree κ hκae μ η).trans
      ((NativePetersson.harmonicProjection_hermitian_compatibility Y P pY hpY F hF
        (gammaDerivative hΓ ν μ) (gammaDerivative hΓ ν η)).1.trans
        (cayley_compatible_integral_eq_pairing (deformedGroup_spec hΓ ν).1 P F hF hS
          (NativePetersson.harmonicProjection Y P pY hpY F hF (gammaDerivative hΓ ν μ))
          (gammaDerivative hΓ ν η)).symm)

end LowDimensionalTopology.Geometry.Teichmuller.NormalizedCoefficientTransport
